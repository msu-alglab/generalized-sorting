# Snapshot 33 Lean verification

The v5 manuscript verifier completed with Lean v4.36.0 and the exact Git
revisions in `project/lake-manifest.json`. All 12 required targets passed,
the whole-project build and axiom audit passed, and LeanChecker freshly
replayed all 1,605 production modules.

The final verification record is `checks/v5_manuscript_verification.json`.
`MANIFEST.json` records a SHA-256 digest for every other file in this checkpoint.
The evidence preserves the original run exactly, including absolute paths
recorded by the verifier. Dependency checkouts, compiled artifacts, and
toolchain binaries are excluded from this archive.

## Reproduce

Use Python 3, Git, and the Lean toolchain pinned in `project/lean-toolchain`
with its `lake` and `leanchecker`. From the project directory, run
`lake build GeneralizedSorting` to materialize the pinned dependencies and
warm the build cache. Run `python3 scripts/verify_v5_manuscript.py` from the
repository root to generate new local evidence. To preserve the archived
evidence separately, run this in a fresh checkout or extraction.
