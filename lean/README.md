<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six numbered main results of version 1 of the paper (Theorems 1.1, 1.3 and 1.4, Corollary 1.2, Propositions 4.2 and 5.1) are proved in Lean 4 with no custom axioms. The numbered results for the Euler equations are proved without any hypothesis. The results for positive viscosity take four published theorems on mild solutions of the Navier–Stokes equations as explicit hypotheses. No step of the paper's own proofs is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof compiles under Lean's kernel with no `sorry` and no custom axioms | passed |
| nanoda | An independent proof checker re-checked the exported proofs of the 8 compared theorems and everything they depend on | passed |
| Comparator | The theorems that are proved are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nested_vortices_unbounded_speed/
<!-- LIVE-LINKS-END -->

# Unforced 2D Flows Can Start Bounded and Speed Up Without Limit — Lean 4 proofs

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_nested_vortices_unbounded_speed).

## Results

Eight statements are compared. Theorems 1.1 and 1.3 appear twice: once for all viscosities `ν ≥ 0`, and once for the Euler equations alone, where nothing is assumed.

| Paper | Lean theorem | Hypotheses |
| --- | --- | --- |
| Theorem 1.1, all `ν ≥ 0` | `NestedVortices.theorem_1_1` | the four published theorems below |
| Theorem 1.1, `ν = 0` | `NestedVortices.theorem_1_1_euler` | none |
| Corollary 1.2 | `NestedVortices.corollary_1_2` | none |
| Theorem 1.3, all `ν ≥ 0` | `NestedVortices.theorem_1_3` | `GlobalMildSolutions`, `SmoothMildSolutions`, `VorticityMaximumPrinciple` |
| Theorem 1.3, `ν = 0` | `NestedVortices.theorem_1_3_euler` | none |
| Theorem 1.4 | `NestedVortices.theorem_1_4` | none |
| Proposition 4.2 | `NestedVortices.proposition_4_2` | none |
| Proposition 5.1 | `NestedVortices.proposition_5_1` | `GlobalMildSolutions`, `SmoothMildSolutions`, `VorticityMaximumPrinciple` |

All statements are in `NestedVortices/Paper/Statements.lean`, all definitions that they use in `NestedVortices/Defs.lean`.

## What is assumed for positive viscosity

[Ga] is Th. Gallay, *Infinite energy solutions of the two-dimensional Navier–Stokes equations*, Ann. Fac. Sci. Toulouse Math. 26 (2017), 979–1027, arXiv:1411.5156. The four hypotheses are written out at the end of `NestedVortices/Defs.lean`.

- `GlobalMildSolutions`: [Ga, Theorem 1.1]. For divergence-free, bounded, uniformly continuous data there is exactly one global mild solution.
- `LinearVelocityBound`: [Ga, estimate (1.13)]. A bound of the maximal speed that is linear in time.
- `SmoothMildSolutions`: [Ga, Remark 2.6]. A mild solution is smooth for positive times and solves the equations with the canonical pressure of [Ga, (2.6)].
- `VorticityMaximumPrinciple`: [Ga, estimate (2.20)]. The maximum of the vorticity does not exceed its initial value.

The finite energy of the solutions with compactly supported data, the energy estimate for the error of the approximate solution, the local comparison of two mild solutions (Lemma 5.2, from `LinearVelocityBound`) and the uniqueness for the Euler equations (Lemma 4.1, for a smooth solution with bounded gradient) are proved.

## What is not in Lean

These remarks of the paper are not part of a numbered result and are not formalized:

- after Corollary 1.2, the ill-posedness in the sense of Elgindi and Masmoudi and the remark on periodic boxes;
- after Theorem 1.3, the normalization of the initial maximum to one, and the initial vorticity tending to zero for `ν > 0`;
- after Theorem 1.4, the integrability of the velocity and of the pressure in `L^r`;
- remarks (2) to (4) of Section 7. Remark (1), the exactly logarithmic growth, is part of `theorem_1_1_euler`.

`WHAT_TO_READ.md` is a guide to the files, and `CLAIM_MAP.tsv` lists the numbered results and lemmas with their Lean statements.

## How to verify

Install [elan](https://github.com/leanprover/elan). Lean 4.37.1 is pinned in `lean-toolchain`. Then run in this folder:

```bash
bash scripts/check.sh
```

The output ends with these lines, among others:

```text
AUDIT PASS: 8 theorems and 2 examples use only Lean's three standard axioms; no sorry.
Your solution is okay!
ALL CHECKS PASSED
```

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
