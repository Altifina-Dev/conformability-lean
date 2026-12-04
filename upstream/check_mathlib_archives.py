"""Compare the publication's mathlib objects with commit-tagged public cache archives."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_mathlib_overlay import PACKAGE, UPSTREAM, check_checkout, mathlib_imports, module_file


ORIGIN = "https://cache.mathlib.org/mathlib4-master/f/"
ARCHIVE_NAME = re.compile(r"[0-9a-f]{16}\.ltar")
HEADER = re.compile(rb"LTR3.{8}(?:\./)?\.lake/build/lib/lean/(Mathlib(?:/[\w']+)+)\.trace\x00", re.S)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def closure(mathlib, overfull):
    pins = {p["name"]: p["rev"] for p in json.loads((PACKAGE / "lake-manifest.json").read_bytes())["packages"]}
    check_checkout(mathlib, pins["mathlib"], ["Mathlib", "Mathlib.lean", "Cache", "lakefile.lean", "lean-toolchain", "lake-manifest.json"])
    check_checkout(overfull, pins["overfull"], ["Overfull", "LeanPool"])
    for package, revision in pins.items():
        if package not in ("mathlib", "overfull"):
            check_checkout(mathlib.parent / package, revision, ["."])
    upstream = json.loads(UPSTREAM.read_bytes())["imported_source_sha256"]
    sources = [*sorted((PACKAGE / "Conformability").glob("*.lean")), PACKAGE / "Conformability.lean"]
    for name, digest in upstream.items():
        src = module_file(overfull, name, ".lean")
        if sha256(src.read_bytes()) != digest:
            raise ValueError(f"Upstream source hash changed: {name}")
        sources.append(src)
    direct = set().union(*(mathlib_imports(src) for src in sources))
    pending = list(direct)
    names = set()
    while pending:
        name = pending.pop()
        if name not in names:
            names.add(name)
            pending.extend(mathlib_imports(module_file(mathlib, name, ".lean")))
    return pins, direct, names


def archive_index(archive_dir, names):
    found = {}
    for path in sorted(archive_dir.glob("*.ltar")):
        with path.open("rb") as stream:
            header = HEADER.match(stream.read(512))
        if header is None:
            continue
        name = header[1].decode("ascii").replace("/", ".")
        if name in names:
            if name in found or not ARCHIVE_NAME.fullmatch(path.name):
                raise ValueError(f"Ambiguous archive for {name}: {path.name}")
            found[name] = path
    return found


def locked_source_keys(found, args, expected_comment):
    """Run the pinned mathlib cache tool's read-only lookup against the locked source search path."""
    roots = [args.mathlib, *(p for p in sorted(args.mathlib.parent.iterdir()) if p != args.mathlib), args.sysroot / "src/lean"]
    env = dict(os.environ, LEAN_SRC_PATH=os.pathsep.join(map(str, roots)), LEAN_SYSROOT=str(args.sysroot),
               MATHLIB_CACHE_DIR=str(args.archives), PATH=str(args.sysroot / "bin") + os.pathsep + os.environ["PATH"])
    batches = [[]]
    length = 0
    for name in sorted(found):
        if length + len(name) + 1 > 28000:
            batches.append([])
            length = 0
        batches[-1].append(name)
        length += len(name) + 1
    verified = {}
    for i, batch in enumerate(batches, 1):
        log = subprocess.check_output([args.cache_exe, "lookup", *batch], env=env, cwd=args.mathlib, text=True)
        lines = log.splitlines()
        for j, line in enumerate(lines):
            name, sep, path = line.partition(": ")
            if not sep or name not in found:
                continue
            if j + 1 >= len(lines) or lines[j + 1].strip() != "comment: " + expected_comment:
                raise ValueError(f"Incorrect cached build revision: {name}")
            if Path(path).name != found[name].name or name in verified:
                raise ValueError(f"Source-key mismatch or duplicate: {name}: {path}")
            verified[name] = Path(path).name
        print(f"Source keys {i}/{len(batches)} ({len(verified)} modules)", flush=True)
    if verified.keys() != found.keys():
        raise ValueError("Incomplete coverage in cache lookup")
    return verified


def compare_objects(found, objects, leantar, temp_root):
    checked = {}
    mismatches = {}
    total_bytes = 0
    for index, (name, archive) in enumerate(sorted(found.items()), 1):
        with tempfile.TemporaryDirectory(dir=temp_root, prefix="mathlib-object-") as work:
            subprocess.run([leantar, "-C", work, "--jobs", "1", "-x", archive], check=True)
            unpacked = module_file(Path(work) / ".lake/build/lib/lean", name, ".olean").read_bytes()
            active = module_file(objects, name, ".olean").read_bytes()
            if active != unpacked:
                mismatches[name] = {"active_sha256": sha256(active), "archive_object_sha256": sha256(unpacked)}
            else:
                total_bytes += len(unpacked)
            checked[name] = {"archive": archive.name, "archive_sha256": sha256(archive.read_bytes()),
                             "object_sha256": sha256(unpacked)}
        if index % 200 == 0:
            print(f"Objects {index}/{len(found)}", flush=True)
    return checked, mismatches, total_bytes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("mathlib", "overfull", "objects", "archives", "leantar", "cache-exe", "sysroot", "temp-root", "receipt"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    for name, value in vars(args).items():
        setattr(args, name, value.resolve())
    if args.receipt.exists():
        raise FileExistsError(args.receipt)
    pins, direct, names = closure(args.mathlib.resolve(), args.overfull.resolve())
    found = archive_index(args.archives, names)
    print(f"{len(direct)} directly imported modules; {len(names)} in closure; {len(found)} retained archives", flush=True)
    expected_comment = "git=mathlib4@" + pins["mathlib"]
    with ThreadPoolExecutor(max_workers=1) as worker:
        key_check = worker.submit(locked_source_keys, found, args, expected_comment)
        checked, mismatches, total_bytes = compare_objects(found, args.objects, args.leantar, args.temp_root)
        verified_keys = key_check.result()
    report = {
        "format": 1, "checker_sha256": sha256(Path(__file__).read_bytes()),
        "source_pin": pins["mathlib"], "overfull_pin": pins["overfull"],
        "graph_source_receipt_sha256": sha256(UPSTREAM.read_bytes()),
        "source_closure_sha256": sha256(("\n".join(sorted(names)) + "\n").encode()),
        "direct_imports": sorted(direct), "closure_count": len(names), "archive_count": len(found),
        "matching_public_objects": len(checked) - len(mismatches), "confirmed_public_object_bytes": total_bytes,
        "origin": ORIGIN, "locked_source_key_count": len(verified_keys), "cache_tool_sha256": sha256(args.cache_exe.read_bytes()),
        "expected_archive_comment": expected_comment,
        "leantar_version": subprocess.check_output([args.leantar, "--version"], text=True).strip(),
        "absent_archives": sorted(names - found.keys()), "mismatches": mismatches, "verified_archives": checked,
    }
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        out.write(json.dumps(report, indent=2) + "\n")
    print(f"Compared {len(checked)} archives, {len(mismatches)} mismatches, {len(names) - len(found)} absent", flush=True)
    return int(bool(mismatches))


if __name__ == "__main__":
    raise SystemExit(main())
