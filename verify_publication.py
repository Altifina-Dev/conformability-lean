"""Clean-build the proof package and check both named manuscript results."""

import argparse
import json
from pathlib import Path

import verify as components


BASE_VERIFIER_SHA256 = "b5dd5338f5fc8bd9c43f1bdaaed1b29fb4e336145e68dd352d4fb6d69f98c163"
PUBLICATION_CHECK = """import Conformability
open Conformability

example : ∃ n₀, MainAt n₀ := Conformability.theorem_1_1
example : ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀ := Conformability.corollary_1_2

example (n₀ : ℕ) : MainAt n₀ ↔
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n + 1 ≤ 2 * G.maxDegree →
        (Nonempty (TotalColoring G (G.maxDegree + 1)) ↔ Admissible G G.maxDegree) := Iff.rfl

example (n₀ : ℕ) : TotalBoundAt n₀ ↔
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * G.maxDegree + 1 → Nonempty (TotalColoring G (G.maxDegree + 2)) := Iff.rfl
"""


def verify_publication(lean, jobs, temp_root):
    base = Path(components.__file__).resolve()
    successor = Path(__file__).resolve()
    if components.sha256(base) != BASE_VERIFIER_SHA256:
        raise ValueError(f"The pinned component verifier changed: {base}")
    running_sha256 = components.sha256(successor)

    # The pinned builder runs this input against the very objects it rebuilt and audited.
    previous_check = components.PUBLICATION_CHECK
    try:
        components.PUBLICATION_CHECK = PUBLICATION_CHECK
        receipt = components.verify(lean, jobs, False, temp_root)
    finally:
        components.PUBLICATION_CHECK = previous_check

    if components.sha256(successor) != running_sha256:
        raise RuntimeError("The publication verifier changed during verification.")
    if receipt["checked_files"][base.name] != BASE_VERIFIER_SHA256:
        raise RuntimeError("The component-verifier receipt does not match the pinned source.")
    receipt["checked_files"][successor.name] = running_sha256
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean from the pinned Lake environment")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--temp-root", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    receipt = verify_publication(args.lean, args.jobs, args.temp_root)
    if args.receipt:
        with args.receipt.open("x", encoding="utf-8", newline="\n") as out:
            out.write(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
    return 0 if receipt["publication_proved"] is True else 1


if __name__ == "__main__":
    raise SystemExit(main())
