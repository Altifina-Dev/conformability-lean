"""Rebuild local Lean modules, audit their axioms, then check the publication statements."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import[ \t]+([A-Za-z0-9_'.]+)", re.M)
UPSTREAM = "upstream/VERIFICATION_CORE_CONSTRUCTIONS.json"
INPUTS = {
    "supplied/Conformability_03Dec2026.tex": "7d9011e69fb418b7254170841cfefd21f30d643085c0358b1ad663af8bd2f2ad",
    "supplied/Conformability_03Dec2026.pdf": "5eb2b629df0f3f43d9cac92b2935f7f337b5c6c5a5d21dae3e6565cdf21169c9",
}
PUBLICATION_CHECK = """import Conformability
open Conformability
example : ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀ := characterization_and_total_bound theorem_1_1
"""


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_lean(command, env, source=None):
    """Retry a transient Windows mapping failure only for an existing Lean object."""
    for delay in (2, 5, 10, 20, 0):
        run = subprocess.run(command, cwd=ROOT, env=env, input=source, capture_output=True,
                             encoding="utf-8", errors="replace")
        if not run.returncode or not delay or os.name != "nt":
            return run
        errors = [line for line in (run.stdout + run.stderr).splitlines() if "error:" in line]
        paths = [re.search(r"failed to read (?:file )?'([^']+\.(?:ir|olean)(?:\.private|\.server)?)'", line)
                 for line in errors]
        if not paths or not all(p and Path(p[1]).is_file() and Path(p[1]).stat().st_size
                                for p in paths):
            return run
        print(f"Retrying an existing Lean object after a read failure ({delay}s).", flush=True)
        time.sleep(delay)


def verify(lean, jobs, components_only, temp_root):
    for name, digest in INPUTS.items():
        if sha256(ROOT / name) != digest:
            raise ValueError(f"Source mismatch: {name}")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    if "version 4.34.1," not in version:
        raise ValueError(f"Expected Lean 4.34.1, got {version}")
    files = sorted((ROOT / "Conformability").glob("*.lean")) + [ROOT / "Conformability.lean"]
    modules = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p for p in files}
    settings = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "Audit.lean", "verify.py")
    module_hashes = {}
    setting_hashes = {name: sha256(ROOT / name) for name in settings}
    dependencies = {}
    upstream = json.loads((ROOT / UPSTREAM).read_bytes())
    upstream_hash = sha256(ROOT / UPSTREAM)
    if upstream_hash != "2f09e942efac6a3074ee49ec63fa3cf28dac4e5d177d7044725004095b145137":
        raise ValueError("The pinned upstream source-build receipt changed.")
    for name, path in modules.items():
        imports = IMPORT.findall(path.read_text(encoding="utf-8"))
        dependencies[name] = {i for i in imports if i in modules}
        missing = [i for i in imports if i.split(".")[0] in {"Overfull", "LeanPool"}
                   and i not in upstream["imported_source_sha256"]]
        if missing:
            raise ValueError(f"{name} imports modules outside the upstream receipt: {missing}")
    reached = set()
    todo = ["Conformability"]
    while todo:
        node = todo.pop()
        if node not in reached:
            reached.add(node)
            todo.extend(dependencies[node])
    if reached != modules.keys():
        raise ValueError(f"Local modules outside the audit: {sorted(modules.keys() - reached)}")
    order = TopologicalSorter(dependencies)
    order.prepare()
    with tempfile.TemporaryDirectory(dir=temp_root, prefix="conformability-check-") as tmp:
        lib = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(lib), env.get("LEAN_PATH", ""))))
        base = [lean, "--root=.", "-DwarningAsError=true"]

        def compile_module(name):
            source = modules[name].relative_to(ROOT)
            before = sha256(modules[name])
            actual_imports = IMPORT.findall(modules[name].read_text(encoding="utf-8"))
            if {i for i in actual_imports if i in modules} != dependencies[name]:
                raise RuntimeError(f"Local import graph changed before checking {name}.")
            target = (lib / source).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            run = run_lean([*base, "-o", str(target), str(source)], env)
            if run.returncode:
                print(run.stdout + run.stderr, flush=True)
                run.check_returncode()
            if before != sha256(modules[name]):
                raise RuntimeError(f"Source changed while checking {name}.")
            return name, before

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while order.is_active():
                layer = order.get_ready()
                for name, digest in pool.map(compile_module, layer):
                    module_hashes[name] = digest
                    print(f"[{len(module_hashes)}/{len(modules)}] {name}", flush=True)
                order.done(*layer)
        audit = run_lean([*base, "Audit.lean"], env)
        if audit.returncode:
            print(audit.stdout + audit.stderr, flush=True)
            audit.check_returncode()
        print(audit.stdout.strip(), flush=True)
        full = None
        diagnostics = ""
        if not components_only:
            test = run_lean([*base, "--stdin"], env, source=PUBLICATION_CHECK)
            full = test.returncode == 0
            diagnostics = (test.stdout + test.stderr).strip()
            print("Publication statement proved." if full else diagnostics, flush=True)
        if (set((ROOT / "Conformability").glob("*.lean")) != set(files[:-1])
                or module_hashes != {name: sha256(path) for name, path in modules.items()}
                or setting_hashes != {name: sha256(ROOT / name) for name in settings}
                or any(sha256(ROOT / name) != digest for name, digest in INPUTS.items())
                or sha256(ROOT / UPSTREAM) != upstream_hash):
            raise RuntimeError("The sources changed during verification. Rebuild the package.")
        return {
            "lean": version,
            "inputs": INPUTS,
            "modules": module_hashes,
            "audit": audit.stdout.strip(),
            "checked_files": setting_hashes,
            "upstream_receipt": UPSTREAM,
            "upstream_receipt_sha256": upstream_hash,
            "publication_statement": PUBLICATION_CHECK,
            "publication_proved": full,
            "publication_diagnostics": diagnostics,
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean from the pinned Lake environment")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--temp-root", type=Path)
    parser.add_argument("--components-only", action="store_true")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    receipt = verify(args.lean, args.jobs, args.components_only, args.temp_root)
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
            out.write(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    raise SystemExit(1 if receipt["publication_proved"] is False else 0)
