# What to read

This is a guide to the Lean 4 proofs of *Unforced 2D Flows Can Start Bounded and Speed Up Without Limit: Navier–Stokes over Time, Euler Instantly*. Theorem numbers are those of version 1 of the paper.

To check what is claimed, two files are enough:

1. `NestedVortices/Defs.lean`: every definition that a statement uses, and at the end the four published theorems that the results for positive viscosity take as hypotheses.
2. `NestedVortices/Paper/Statements.lean`: the eight statements, with their proofs from the library.

`RegistryChallenge.lean` holds the same definitions and statements in one file, with open proofs. Comparator checks that the proved theorems have exactly these statements.

## Comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions

- **The solution.** `IsTheSolution ν u₀ u` says that `u` is a solution with viscosity `ν` and data `u₀`, that it is continuous on `[0,∞) × ℝ²`, and that every solution with these data agrees with it almost everywhere.
- **Positive viscosity.** `IsMildSolution` is the integral equation with the Oseen kernel, for functions of time with values in the divergence-free, bounded, uniformly continuous fields.
- **Euler equations.** `IsBoundedEulerSolution` is the class of Section 1.1: distributional solutions with the canonical pressure, whose velocity and vorticity are bounded on bounded time intervals, and which attain the data in `L¹_loc`. `IsWeakEulerSolution` is the class of Section 1.2: weak solutions in `C([0,∞); L²)`. `IsSmoothEulerSolution` is a classical smooth solution.
- **The pressure.** `IsCanonicalPressure v p` says `p = ∑ RᵢRⱼ(vᵢvⱼ)` by duality, up to a constant. This excludes a uniform pressure gradient.
- **The construction.** `nestedFlow g J` is the field `u^J` of Section 4, with the centres `centre` and the time `alignTime J = π 9^J`.

`Witnesses.lean` shows that a constant field belongs to the data space and is a mild solution for every positive viscosity.

## How each statement is read

- **Theorem 1.1** (`theorem_1_1`): for every `ν ≥ 0` there are `c > 0` and data, bounded together with all derivatives, whose solution satisfies `‖u(t)‖_∞ ≥ c log(2 + t)` for all `t ≥ 0`. The statement also says that the data have infinite energy. `theorem_1_1_euler` is the case `ν = 0`, with a smooth solution and a matching upper bound.
- **Corollary 1.2** (`corollary_1_2`): as printed.
- **Theorem 1.3** (`theorem_1_3`): the constant `c` depends on `K` only. `T₀` and the bounds `B m` of the initial derivatives depend on `K` and `ν`, not on `T`. That the inequality (1.3) fails is written as the negation of the inequality for all centres `x`. `theorem_1_3_euler` is the case `ν = 0`.
- **Theorem 1.4** (`theorem_1_4`): parts (1), (2) and (3) are marked in the statement. The last clause is the first sentence of the paragraph "Smooth solutions" after the theorem.
- **Proposition 4.2** (`proposition_4_2`): for every cutoff function `g` as in Section 4.
- **Proposition 5.1** (`proposition_5_1`): the constant `δ` may depend on the cutoff function `g`, which the paper fixes.

## The library

| Files in `NestedVortices/` | Content |
| --- | --- |
| `Basic`, `Calculus`, `Series`, `DiscCutoff` | plane vector calculus, rotations, `L^q` norms, cutoffs |
| `Nest`, `DerivBounds`, `FlowBounds` | Lemma 3.1 for the vortices of the paper, and Proposition 4.2 |
| `Superposition`, `EulerMain` | Theorems 1.1 and 1.3 and Corollary 1.2 for the Euler equations |
| `SmoothToWeak`, `Potential` | smooth solutions belong to the solution class; the potential of a test function with mean zero |
| `UniquenessDefs`, `UniquenessConv`, `UniquenessWeight`, `UniquenessPair`, `UniquenessTransport`, `UniquenessPressure`, `UniquenessSpace` | Lemma 4.1: the estimate at one time |
| `UniquenessOneDim`, `UniquenessTested`, `UniquenessPrimitive`, `UniquenessTime`, `Uniqueness` | Lemma 4.1: the energy identity and the conclusion |
| `Oseen`, `Mild`, `MildWeights`, `MildL2`, `MildLocal` | the Oseen kernel, finite energy of mild solutions, Lemma 5.2 |
| `HeatVortex`, `HeatVortexBounds`, `Residual`, `PressureTail`, `Energy`, `VorticitySup`, `Viscous` | Proposition 5.1 |
| `ViscousMain`, `ViscousDiscs` | Theorems 1.1 and 1.3 for positive viscosity |
| `ZeroDefs`, `ZeroShell`, `Lacunary`, `ZeroFlow`, `ZeroRegular`, `ZeroMain` | Lemmas 6.1, 6.2, 6.3 and Theorem 1.4 |
| `Assembly`, `Paper/Statements` | the numbered results |

## Where the Lean proof differs from the printed one

- **Lemma 3.1** is proved for the vortices of the paper, with a pressure and a stream function whose support lies in the same disc. The printed formula for the pressure is not stated.
- **Lemma 4.1** is proved for a smooth solution `u` with bounded velocity and gradient, and every other solution `v` in the class. This is the case that the paper uses. Instead of the regularity of `v`, the proof uses the mollified difference of the two solutions, tested with its own localized mollification.
- **Proposition 5.1.** The last step uses an elementary bound of the maximal speed by the energy and the maximum of the vorticity, in place of the interpolation inequality (5.2) with the `L⁴` norm of the gradient.
- **Finite energy.** The paper says that the mild solution with compactly supported data is the solution of finite energy. In Lean a weighted estimate of the integral equation shows that the energy of the mild solution is bounded on bounded time intervals.

## The checks

- **Lean 4** compiles all files. `PrintAxioms.lean` prints the axioms of the eight theorems and of the examples. They are Lean's three standard axioms.
- **Comparator** compares the eight statements in `RegistryChallenge.lean` with the proved theorems, together with all definitions that they use.
- **nanoda** is an independent proof checker. It checked the exported proofs of the eight theorems and everything they depend on.

`scripts/check.sh` runs the build, the search for `sorry` and axioms, and Comparator.
