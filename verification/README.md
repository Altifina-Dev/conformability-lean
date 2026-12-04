# Verification record

The original clean build verified Theorem 1.1 and Corollary 1.2 of *A proof of
the Conformability Conjecture*, including the common order threshold. The
reference is the manuscript dated 2 December 2026 and received on 3 December.
The full record lists the hashes of the checked sources, the declarations
tested, and the result of the transitive axiom audit. A separate check
transported the two results to arbitrary finite vertex types.
[Clean-build record](publication.json) · [Finite-graph record](finite-graphs.json)

The 461 Lean modules, the toolchain, the Lake manifest, the axiom audit, and
the two Python verification scripts have the hashes in the original clean-build
record. The 105 Overfull and LeanPool modules used by the build matched the
pinned upstream release. All 1,841 public mathlib objects used by the proof
were checked against official archives or fresh builds of the locked source.
[Upstream source and object checks](../upstream/VERIFICATION_CORE_CONSTRUCTIONS.json) · [mathlib dependency check](../upstream/MATHLIB_SOURCE_COVERAGE.json)

The [Lean commands in the README](../README.md#reproduce-the-checks) run
directly from this repository. To repeat the original manuscript hash check as
well, place your copies of the reference TeX and PDF in `supplied/` with
the filenames below. After the Lake build, run
`lake env python3 -B verify_publication.py --receipt reproduction.json`
with Python 3.11 or later. Use `python` on Windows if that is how Python
is installed, and choose a new receipt filename for each run.

| Reference file | SHA-256 |
| --- | --- |
| `Conformability_03Dec2026.tex` | `7d9011e69fb418b7254170841cfefd21f30d643085c0358b1ad663af8bd2f2ad` |
| `Conformability_03Dec2026.pdf` | `5eb2b629df0f3f43d9cac92b2935f7f337b5c6c5a5d21dae3e6565cdf21169c9` |
