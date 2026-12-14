# Teapot Theorem 1, upper part: a Lean 4 kernel proof

This repository holds a Lean 4 proof, checked by the Lean kernel, of the upper part of Theorem 1 of the paper
"A square-root bound for Thurston's Master Teapot, sharp to sixteen digits in kneading form"
(version 2: DOI 10.5281/zenodo.24575999).

## The statement

`TeapotBridge.teapot_upper_inf_unconditional` (in `KC/Assembly.lean`): for every admissible kneading sequence `K`
over `{L, R}` whose kneading determinant `D_K` has a zero in `(0, 1)`, with growth rate
`s(K) ≥ q₀ = 3062231401312029/2000000000000000`, the point `1/s(K)` is the only zero of `D_K` in the closed disc
`|t| ≤ s(K)^(-1/2)`, and that zero is simple. `teapot_upper_per_unconditional` is the same for periodic sequences.

Both depend only on the axioms `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no
`native_decide`, and no added axiom.

## Layout

| Folder | Content |
|---|---|
| `TeapotBridge/` | Definitions (`DK`, admissibility, `checkCert`), the reduction from a passing certificate to the theorem, and the certificate data (`UpperCert.lean`, 368 nodes). |
| `RouchePort/` | Rouché's theorem and a zero count on discs, ported from another project (see `NOTICE.md`). |
| `KC/B01.lean` … `KC/B11.lean` | 299 lemmas, one per certificate record, each proved by `decide +kernel`. |
| `KC/Assembly.lean` | 368 per-node lemmas assembled bottom-up, `checkCert certRoot = true`, and the two theorems. |
| `tools/` | The scripts that generated the `KC/` files from the certificate. |
| `logs-original-run-2026-12-14/` | Timings and output of the first run. |
| `timestamps/` | RFC 3161 time-stamp tokens for the first run, the independent review and this copy, with instructions to check them. |

## Rebuild

```
lake exe cache get
lake build
```

The eleven batch files are slow: on an Apple M-series laptop the first run took between 20 and 85 minutes per
batch, about 85 minutes of wall time with nine in parallel, and up to 9 GB of memory per batch. The last lines of
the build print the axioms of the three theorems.

`build_local.sh` is the script used for the rebuild recorded in `logs/`; it calls `lean` directly against an
existing Mathlib build.

## What has and has not been checked

- The Lean kernel accepted every file. A second replay with `leanchecker` was run on the original build.
- One independent review (a fresh model instance, read-only) compared the Lean statements with the paper's
  definitions and rebuilt the certificate tree from the deposited JSON; it found no difference that weakens the
  theorem.
- No human specialist has checked the correspondence between the Lean definitions and the paper's.
- The lower end of the threshold bracket and the pen steps of the paper are not in this repository.

## Licence

Apache-2.0 (see `LICENSE`). Third-party notice in `NOTICE.md`.
