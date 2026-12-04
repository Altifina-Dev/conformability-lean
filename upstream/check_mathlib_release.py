"""Account for every mathlib public object by the pinned archive or a locked-source rebuild."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import check_mathlib_archives as archives
import check_mathlib_overlay as common


ARCHIVE_RECEIPT = common.PACKAGE / "upstream/MATHLIB_ARCHIVE_COVERAGE.json"
ARCHIVE_SHA256 = "1ddb56364b2beb603c2b1b27dbb72855e6cf41f6d9977018699e3878adff8890"
OVERLAY_CHECKER_SHA256 = "01e89c10bdd131f89f21480309db02185f4611343ac1a959ff636fc7305d96f7"
TUTTE = "Mathlib.Combinatorics.SimpleGraph.Tutte"


def object_family(root, name):
    return {suffix: common.digest(path) for suffix in common.SUFFIXES
            if (path := common.module_file(root, name, suffix)).is_file()}


def build_family(args, name):
    source = common.module_file(args.mathlib, name, ".lean")
    target = common.module_file(args.build_dir, name, ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(args.objects), env.get("LEAN_PATH"))))
    env["LEAN_NUM_THREADS"] = "1"
    subprocess.run([args.lean, "--root=.", "-o", target, source.relative_to(args.mathlib).as_posix()],
                   cwd=args.mathlib, env=env, check=True)
    return {"source_sha256": common.digest(source), "object_sha256": object_family(args.build_dir, name)}


def verify(args):
    script = Path(__file__)
    script_hash = common.digest(script)
    if common.digest(Path(common.__file__)) != OVERLAY_CHECKER_SHA256 or common.digest(ARCHIVE_RECEIPT) != ARCHIVE_SHA256:
        raise ValueError("A prerequisite checker or receipt changed")
    receipt = json.loads(ARCHIVE_RECEIPT.read_bytes())
    if common.digest(Path(archives.__file__)) != receipt["checker_sha256"] or common.digest(common.UPSTREAM) != common.UPSTREAM_HASH:
        raise ValueError("The archive checker or upstream graph library receipt changed")
    pins, direct, names = archives.closure(args.mathlib, args.overfull)
    source_digest = archives.sha256(("\n".join(sorted(names)) + "\n").encode())
    if (source_digest != receipt["source_closure_sha256"] or sorted(direct) != receipt["direct_imports"]
            or pins["mathlib"] != receipt["source_pin"] or pins["overfull"] != receipt["overfull_pin"]):
        raise ValueError("The current locked sources differ from the archive comparison")
    tracked = set(subprocess.check_output(["git", "-c", f"safe.directory={args.mathlib.as_posix()}",
                  "-C", str(args.mathlib), "ls-files", "-z", "Mathlib", "Mathlib.lean"], text=True).split("\0"))
    for name in names:
        if common.module_file(args.mathlib, name, ".lean").relative_to(args.mathlib).as_posix() not in tracked:
            raise ValueError(f"Untracked mathlib source: {name}")
    official = set(receipt["verified_archives"]) - set(receipt["mismatches"])
    rebuild = set(receipt["absent_archives"]) | set(receipt["mismatches"])
    if official & rebuild or names != official | rebuild:
        raise ValueError("The archive and source-build classes do not partition the import closure")
    for name in official:
        if common.digest(common.module_file(args.objects, name, ".olean")) != receipt["verified_archives"][name]["object_sha256"]:
            raise ValueError(f"Previously verified archive object changed: {name}")

    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.34.1," not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    if args.build_dir.exists():
        raise FileExistsError(f"Use a new empty destination: {args.build_dir}")
    args.build_dir.mkdir(parents=True)
    checked = {}
    for index, name in enumerate(sorted(rebuild), 1):
        fresh = build_family(args, name)
        live = object_family(args.objects, name)
        if not live.get(".olean") or live != fresh["object_sha256"]:
            raise ValueError(f"Rejected locked-source rebuild for {name}: active={live}, fresh={fresh}")
        checked[name] = fresh
        print(f"[{index}/{len(rebuild)}] {name}", flush=True)

    entry = receipt["verified_archives"][TUTTE]
    archive = args.archives / entry["archive"]
    comment = subprocess.check_output([args.leantar, "-k", archive], text=True).strip()
    if common.digest(archive) != entry["archive_sha256"] or comment != receipt["expected_archive_comment"]:
        raise ValueError("The official Tutte archive or its source pin changed")
    with tempfile.TemporaryDirectory(dir=args.build_dir, prefix="official-") as work:
        subprocess.run([args.leantar, "-C", work, "--jobs", "1", "-x", archive], check=True)
        official_tutte = object_family(Path(work) / ".lake/build/lib/lean", TUTTE)
    if official_tutte != object_family(args.objects, TUTTE) or set(official_tutte) != set(common.SUFFIXES):
        raise ValueError("The imported Tutte object family differs from the official locked archive")
    raw_tutte = build_family(args, TUTTE)
    differing = sorted(k for k in set(official_tutte) | set(raw_tutte["object_sha256"])
                       if official_tutte.get(k) != raw_tutte["object_sha256"].get(k))
    common.check_checkout(args.mathlib, pins["mathlib"], ["Mathlib", "Mathlib.lean"])
    if common.digest(script) != script_hash:
        raise RuntimeError("The release checker changed during verification")
    return {"format": 1, "checker_sha256": script_hash, "archive_checker_sha256": receipt["checker_sha256"],
            "import_reader_sha256": OVERLAY_CHECKER_SHA256, "archive_receipt_sha256": ARCHIVE_SHA256,
            "upstream_receipt_sha256": common.UPSTREAM_HASH, "lean": version, "source_pin": pins["mathlib"],
            "overfull_pin": pins["overfull"], "source_closure_sha256": source_digest,
            "public_objects_in_closure": len(names), "public_objects_matching_archive": len(official),
            "complete_families_matching_source_rebuild": len(checked), "rebuilt": checked,
            "tutte_archive": {"url": receipt["origin"] + archive.name, "archive_bytes": archive.stat().st_size,
                              "archive_sha256": common.digest(archive), "comment": comment,
                              "object_sha256": official_tutte},
            "tutte_plain_compiler_comparison": {**raw_tutte, "differs_from_official_for": differing}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("lean", "leantar", "mathlib", "overfull", "objects", "archives", "build-dir", "receipt"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    for key, path in vars(args).items():
        setattr(args, key, path.resolve())
    if args.receipt.exists():
        raise FileExistsError(args.receipt)
    report = verify(args)
    with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
        out.write(json.dumps(report, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
