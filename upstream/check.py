"""Verify the published Overfull sources and the imports used by Conformability."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COMMIT = "c9cc8669b7b75c8e002a71966374857ea65efc07"
SOURCE_RECEIPT = "0fe2e7858fbf7178ac39e57e0b33b12460813c32d7294762d219f3dd67c7d55b"
WINDOWS_INVENTORY = "87e3e627ad2a2865f9d8a542283bd56de814ac2d751851eec9ca28c929ed6871"
MODULE = re.compile(r"^(?:(?:public|private|meta)\s+)*import[ \t]+([A-Za-z0-9_'.]+)", re.M)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_head(directory):
    cmd = ["git", "-c", f"safe.directory={directory.as_posix()}", "-C", str(directory),
           "rev-parse", "--verify", "HEAD"]
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def local_imports(path):
    lines = MODULE.findall(path.read_text(encoding="utf-8"))
    return {m for m in lines if m.split(".")[0] in {"Overfull", "LeanPool"}}


def checked_sources(source):
    with (ROOT / "lakefile.toml").open("rb") as file:
        requires = tomllib.load(file)["require"]
    require(any(p["name"] == "overfull" and p["rev"] == COMMIT
                and p["git"].removesuffix(".git") == "https://github.com/Altifina-Dev/overfull-lean"
                for p in requires), "Local Lake configuration does not pin the expected Overfull source")
    require(git_head(source) == COMMIT, "Overfull checkout is at a different commit")
    receipt = source / "verification/v60-source-audit.json"
    require(digest(receipt) == SOURCE_RECEIPT, "Overfull clean-build receipt changed")
    data = json.loads(receipt.read_bytes())
    require(data["warning_as_error"] and data["publication_statements_proved"]
            and not data["modules_from_local_checkpoint"], "Unexpected upstream build scope")
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        require(digest(source / name) == data["project_inputs"][name], f"Changed upstream {name}")
    require(digest(ROOT / "lean-toolchain") == data["project_inputs"]["lean-toolchain"],
            "The local and upstream toolchains do not match")
    pins = {}
    for module in data["modules"]:
        filename = module["source"]
        require(digest(source / filename) == module["sha256"], f"Changed upstream {filename}")
        pins[Path(filename).with_suffix("").as_posix().replace("/", ".")] = module["sha256"]
    files = sorted((ROOT / "Conformability").rglob("*.lean")) + list(ROOT.glob("*.lean"))
    direct = set().union(*(local_imports(f) for f in files))
    require(direct, "No local Overfull imports found")
    dependencies = {}
    pending = set(direct)
    while pending:
        name = pending.pop()
        require(name in pins, f"Unverified module {name}")
        path = source / Path(*name.split(".")).with_suffix(".lean")
        dependencies[name] = local_imports(path)
        pending.update(dependencies[name] - dependencies.keys())
    return direct, dependencies, {m: pins[m] for m in sorted(dependencies)}, len(pins)


def check_lake(source, manifest):
    upstream = json.loads((source / "lake-manifest.json").read_bytes())["packages"]
    expected = {p["name"]: p["rev"] for p in upstream}
    expected["overfull"] = COMMIT
    lock = json.loads(manifest.read_bytes())
    packages = {p["name"]: p["rev"] for p in lock["packages"]}
    require(packages == expected, "Resolved package revisions differ from the upstream lock")
    base = manifest.parent / lock["packagesDir"]
    for name, revision in packages.items():
        require(git_head((base / name).resolve()) == revision, f"Checkout mismatch for {name}")
    return dict(sorted(packages.items()))


def check_binary_library(library, dependencies):
    inventory = HERE / "WINDOWS_OBJECTS.json"
    require(digest(inventory) == WINDOWS_INVENTORY, "Recorded Windows object inventory changed")
    frozen = json.loads(inventory.read_bytes())
    require(frozen["overfull_commit"] == COMMIT, "Object inventory belongs to a different commit")
    checked = {}
    for name in sorted(dependencies):
        require(name in frozen["modules"], f"No recorded Windows objects for {name}")
        stem = Path(*name.split("."))
        for suffix, expected in frozen["modules"][name].items():
            path = stem.with_suffix(suffix)
            require(digest(library / path) == expected, f"Object mismatch for {path}")
            checked[path.as_posix()] = expected
    return checked


def rebuild(source, lean, out, dependencies, jobs):
    inherited = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    for path in inherited:
        require(not (path / "Overfull").exists() and not (path / "LeanPool").exists(),
                f"Remove previous project objects from LEAN_PATH for a source rebuild: {path}")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    require("version 4.34.1," in version, f"Unexpected compiler: {version}")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *inherited])))

    def compile_one(module):
        stem = Path(*module.split("."))
        target = (out / stem).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "--root=.", "-DwarningAsError=true", "-o", str(target),
               str(stem.with_suffix(".lean"))]
        for attempt in range(5):
            result = subprocess.run(cmd, cwd=source, env=env, capture_output=True)
            if result.returncode == 0:
                break
            message = (result.stdout + result.stderr).decode("utf-8", errors="replace")
            transient = os.name == "nt" and ("failed to read file" in message or "std::bad_alloc" in message)
            if not transient or attempt == 4:
                raise RuntimeError(f"{module}: {message.strip()}")
            print(f"Retrying {module} after a Windows module-mapping failure.", flush=True)
            time.sleep(5 * (attempt + 1))
        return module

    order = TopologicalSorter(dependencies)
    order.prepare()
    completed = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            layer = sorted(order.get_ready())
            for name in pool.map(compile_one, layer):
                completed += 1
                print(f"[{completed}/{len(dependencies)}] {name}", flush=True)
            order.done(*layer)
    outputs = {p.relative_to(out).as_posix(): digest(p) for p in sorted(out.rglob("*")) if p.is_file()}
    return {"lean": version, "object_sha256": outputs}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, default=ROOT / ".lake/packages/overfull")
    cli.add_argument("--lake-manifest", type=Path, help="also check all resolved package checkouts")
    cli.add_argument("--library", type=Path, help="validate the recorded Windows import objects")
    cli.add_argument("--rebuild", type=Path, help="build the entire import closure in a new directory")
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--receipt", type=Path, help="save a new JSON verification receipt")
    args = cli.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    source = args.source.resolve()
    direct, dependencies, hashes, total = checked_sources(source)
    receipt = {"overfull_commit": COMMIT, "clean_upstream_receipt_sha256": SOURCE_RECEIPT,
               "audited_upstream_sources": total, "direct_imports": sorted(direct),
               "imported_source_sha256": hashes}
    if args.lake_manifest:
        receipt["lake_checkouts"] = check_lake(source, args.lake_manifest.resolve())
    if args.library:
        receipt["recorded_object_sha256"] = check_binary_library(args.library.resolve(), dependencies)
    if args.rebuild:
        receipt["source_rebuild"] = rebuild(source, args.lean, args.rebuild.resolve(), dependencies, args.jobs)
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
            out.write(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    print(f"Verified {total} source files at {COMMIT}. The local project uses {len(hashes)} of them.")


if __name__ == "__main__":
    main()
