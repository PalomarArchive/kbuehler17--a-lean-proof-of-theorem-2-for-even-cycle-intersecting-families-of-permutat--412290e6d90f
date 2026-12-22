# Doubling Up in Eventown: A Lean Proof of Theorem 2 for Even-Cycle-Intersecting Families of Permutations

This Lean package formalizes Theorem 2 and the general statement of Corollary 3 of Kevin Buehler's [version 9 preprint](https://doi.org/10.5281/zenodo.25393292). A family of permutations in S_n is even-cycle-intersecting if the quotient a⁻¹b of any two distinct members has a cycle of even length; in Lean the cycle is represented by a point with even least period. M(n) is the largest size of such a family.

- **Theorem 2.** An even-cycle-intersecting family in S_m gives one in S_(2m) with 2^m times as many members, so M(2m) ≥ 2^m M(m). Iterating, for n = 2^r d, M(n) ≥ 2^(n−d) M(d).
- **Corollary 3.** If d ≥ 3 is odd and S_d has an even-cycle-intersecting family with 2^(d−2) members, then M(2^r d) = 2^(2^r d − 2) for every r.

The construction replaces each point i by a pair (i, 0), (i, 1). A permutation σ and a bit vector x give the permutation (i, b) ↦ (σ(i), b xor x_i). Projecting onto the first coordinate carries the quotient of two lifts to the quotient of the original permutations, so a point lying over an even cycle has even least period. Two lifts of the same permutation differ by swaps of paired points.

## Source and scope

The compared declarations are in `Challenge.lean`, namespace `ECIRegistration`, which imports only Mathlib:

| Declaration | Statement |
| --- | --- |
| `theorem2` | Theorem 2, first sentence (one doubling step) |
| `theorem2_iterated` | Theorem 2, second sentence (n = 2^r d) |
| `corollary3` | Corollary 3, general statement (exact value from the odd part) |

`Solution.lean` proves each one with a single call into `ECI/Doubling.lean`. The two Theorem 2 statements use no upper bound. Corollary 3 also uses the upper bound M(n) ≤ 2^(n−2) of Theorem 1, for n ≥ 3 not a power of two. For that bound, `ECI/Parity.lean` and `ECI/ThmA.lean` are byte-identical to the [Theorem 1 entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000136&version=1).

The statements are about families. They imply the statements about M. Corollary 3 takes as its hypothesis a family of size 2^(d−2) in S_d, which by Theorem 1 is equivalent to M(d) = 2^(d−2). Both Theorem 2 statements also cover m = 0 and even d, which the preprint excludes. Version 9 contains a Lean proof of the one-step doubling and written proofs of the iterated form and Corollary 3. This package adds Lean proofs of the iterated doubling theorem and the general statement of Corollary 3 to the coverage reported in version 9.

Nathan Lindzey's [Eventown paper](https://arxiv.org/abs/2601.12613) proves the general bound 2^(n−1), attained when n is a power of two. Alexander Wilms's [Lean formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000111&version=1) of a 32-member family in S_7, combined with Corollary 3, gives M(7 · 2^r) = 2^(7 · 2^r − 2). No human peer review is claimed. AI assistance is disclosed in `formalization.yaml` and the preprint.

## Checks

With the pinned toolchain (Lean v4.37.0-rc2) and the dependencies in `lake-manifest.json`, run `lake exe cache get`, then `lake build Challenge Solution`. The three intentional `sorry`s in `Challenge.lean`, one per statement, are the comparison targets. The solution does not import it.

In the private check, the package built with no `sorry` in the proof development. `Check.lean` prints the axioms of the three declarations: only `propext`, `Classical.choice` and `Quot.sound`. A separate AI reviewer compiled every file on the pinned toolchain, confirmed the axioms, and showed in Lean that the three statements imply the preprint's statements about M. Neither check ran `lake comparator`. The hosted Palomar preflight (GitHub Actions, 21 December 2026, run https://github.com/kbuehler17/a-lean-proof-of-theorem-2-for-even-cycle-intersecting-families-of-permutations/actions/runs/50848205888) passed on commit `4b3014a0321ed31825310778ca58ef48d86ed37e`: Comparator accepted all three declarations, and the Lean kernel, con-ron and nanoda accepted the proof, with no warnings or errors.

The Lean code is Apache-2.0. The version 9 preprint is linked, not bundled. The companion note `note/doubling-eventown.pdf` (source `note/doubling-eventown.tex`) gives the proofs of Theorem 2 and Corollary 3 and describes the Lean statements. It is not part of the Lean build. The note is licensed CC BY 4.0.
