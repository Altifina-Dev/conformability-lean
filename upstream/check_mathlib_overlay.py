"""Rebuild the supplemental mathlib objects used by the publication proof from the locked sources."""

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


PACKAGE = Path(__file__).resolve().parents[1]
UPSTREAM = PACKAGE / "upstream/VERIFICATION_CORE_CONSTRUCTIONS.json"
UPSTREAM_HASH = "2f09e942efac6a3074ee49ec63fa3cf28dac4e5d177d7044725004095b145137"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
KEY_MODULES = {"Mathlib.Combinatorics.SimpleGraph.Tutte", "Mathlib.Data.Fintype.Perm"}
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?[ \t]+([A-Za-z0-9_'.]+)[ \t]*$")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module_file(root, name, suffix):
    return root / (name.replace(".", "/") + suffix)


def mathlib_imports(path):
    names = set()
    depth = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        # Read only the Lean module header, ignoring its nested comments.
        text = []
        i = 0
        while i < len(line):
            token = line[i:i + 2]
            if token == "/-":
                depth += 1
                i += 2
            elif depth and token == "-/":
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif token == "--":
                break
            else:
                text.append(line[i])
                i += 1
        code = "".join(text).strip()
        if not code or code in ("module", "prelude"):
            continue
        match = IMPORT.fullmatch(code)
        if not match:
            if re.match(r"^(?:(?:public|private|meta)\s+)*import\b", code):
                raise ValueError(f"Unrecognized import in {path}: {code}")
            break
        name = match[1]
        if name == "Mathlib" or name.startswith("Mathlib."):
            names.add(name)
    return names


def check_checkout(path, revision, files):
    command = ["git", "-c", f"safe.directory={path.as_posix()}", "-C", str(path)]
    head = subprocess.check_output([*command, "rev-parse", "HEAD"], text=True).strip()
    if head != revision:
        raise ValueError(f"Expected {revision} in {path}, got {head}")
    changed = subprocess.check_output([*command, "diff", "--name-only", "HEAD", "--", *files], text=True)
    if changed.strip():
        raise ValueError(f"Tracked source changes in {path}: {changed}")


def equal_bytes(a, b):
    return a.is_file() and b.is_file() and (os.path.samefile(a, b) or digest(a) == digest(b))


def verify(lean, mathlib, overfull, overlay, baseline, temp_root):
    script_sha256 = digest(Path(__file__))
    manifest = json.loads((PACKAGE / "lake-manifest.json").read_bytes())
    pinned = {entry["name"]: entry["rev"] for entry in manifest["packages"]}
    check_checkout(mathlib, pinned["mathlib"], ["Mathlib", "Mathlib.lean"])
    check_checkout(overfull, pinned["overfull"], ["LeanPool", "Overfull"])
    if digest(UPSTREAM) != UPSTREAM_HASH:
        raise ValueError("The published upstream receipt changed.")
    upstream = json.loads(UPSTREAM.read_bytes())
    inputs = sorted((PACKAGE / "Conformability").glob("*.lean")) + [PACKAGE / "Conformability.lean"]
    for name, sha256 in upstream["imported_source_sha256"].items():
        source = module_file(overfull, name, ".lean")
        if digest(source) != sha256:
            raise ValueError(f"Upstream source changed: {name}")
        inputs.append(source)

    direct = set().union(*(mathlib_imports(source) for source in inputs))
    dependencies = {}
    todo = list(direct)
    while todo:
        name = todo.pop()
        if name not in dependencies:
            dependencies[name] = mathlib_imports(module_file(mathlib, name, ".lean"))
            todo.extend(dependencies[name])
    if not KEY_MODULES.issubset(dependencies):
        raise ValueError("The expected Tutte and permutation modules are outside the import closure.")
    tracked = set(subprocess.check_output(["git", "-c", f"safe.directory={mathlib.as_posix()}",
        "-C", str(mathlib), "ls-files", "-z", "Mathlib", "Mathlib.lean"], text=True).split("\0"))
    for name in dependencies:
        if module_file(mathlib, name, ".lean").relative_to(mathlib).as_posix() not in tracked:
            raise ValueError(f"The locked mathlib revision does not track {name}")

    selected = set(KEY_MODULES)
    extras = {}
    for name in sorted(dependencies):
        candidate = module_file(overlay, name, ".olean")
        if not candidate.is_file():
            raise ValueError(f"The active mathlib tree is missing {name}")
        for suffix in SUFFIXES:
            active = module_file(overlay, name, suffix)
            standard = module_file(baseline, name, suffix)
            if (active.exists() or standard.exists()) and not equal_bytes(active, standard):
                extras.setdefault(name, []).append(suffix)
                selected.add(name)

    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.34.1," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(overlay), env.get("LEAN_PATH", "")])
    env["LEAN_NUM_THREADS"] = "1"
    checked = {}
    order = [name for name in TopologicalSorter(dependencies).static_order() if name in selected]
    print(f"{len(dependencies)} mathlib modules in the closure, rebuilding {len(order)} modules", flush=True)
    with tempfile.TemporaryDirectory(dir=temp_root, prefix="mathlib-object-audit-") as scratch:
        for index, name in enumerate(order, 1):
            source = module_file(mathlib, name, ".lean")
            target = module_file(Path(scratch), name, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([lean, "--root=.", "-o", str(target), source.relative_to(mathlib).as_posix()],
                           cwd=mathlib, env=env, check=True)
            hashes = {}
            for suffix in SUFFIXES:
                fresh = module_file(Path(scratch), name, suffix)
                live = module_file(overlay, name, suffix)
                if fresh.exists() or live.exists():
                    if not equal_bytes(fresh, live):
                        raise ValueError(f"{name}{suffix} differs from a rebuild of the locked source")
                    hashes[suffix] = digest(live)
            checked[name] = {"source_sha256": digest(source), "object_sha256": hashes}
            print(f"[{index}/{len(order)}] {name}", flush=True)

    check_checkout(mathlib, pinned["mathlib"], ["Mathlib", "Mathlib.lean"])
    if digest(Path(__file__)) != script_sha256:
        raise RuntimeError("The supplemental checker changed during verification.")
    return {"lean": version, "checker_sha256": script_sha256, "mathlib_commit": pinned["mathlib"],
            "overfull_commit": pinned["overfull"], "upstream_receipt_sha256": UPSTREAM_HASH,
            "project_source_count": len(inputs) - len(upstream["imported_source_sha256"]),
            "upstream_source_count": len(upstream["imported_source_sha256"]),
            "direct_mathlib": sorted(direct), "closure_module_count": len(dependencies),
            "baseline_tree": baseline.name, "supplemental_objects": extras, "rebuilt": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--mathlib", required=True, type=Path, help="Checkout at the Lake lock revision")
    parser.add_argument("--overfull", required=True, type=Path, help="Checkout at the Lake lock revision")
    parser.add_argument("--overlay", required=True, type=Path, help="Active directory containing Mathlib/")
    parser.add_argument("--baseline", required=True, type=Path, help="Earlier mathlib object tree")
    parser.add_argument("--temp-root", type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    args = parser.parse_args()
    receipt = verify(args.lean.resolve(), args.mathlib.resolve(), args.overfull.resolve(),
                     args.overlay.resolve(), args.baseline.resolve(), args.temp_root)
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        out.write(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
