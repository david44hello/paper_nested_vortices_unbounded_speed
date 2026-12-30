-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The statements for "Unforced 2D Flows Can Start Bounded and Speed Up Without Limit"

This file holds all definitions, the published theorems that the viscous results take as
hypotheses, and the eight statements with open proofs.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Planar vector calculus -/

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The standard basis vectors of the plane. -/
def basisVec (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

/-- `x^⊥ = (-x₂, x₁)`. -/
def perp (x : Plane) : Plane := !₂[-x 1, x 0]

/-- `e(θ) = (cos θ, sin θ)`. -/
def unitVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The divergence `∂₁v₁ + ∂₂v₂`. -/
def divergence (v : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ v x (basisVec 0) 0 + fderiv ℝ v x (basisVec 1) 1

/-- The vorticity `∂₁v₂ - ∂₂v₁`. -/
def vorticity (v : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ v x (basisVec 0) 1 - fderiv ℝ v x (basisVec 1) 0

/-- The second partial derivative `∂ᵢ∂ⱼN`. -/
def secondPartial (i j : Fin 2) (N : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ N y (basisVec j)) x (basisVec i)

/-- The norm of `L^∞(ℝ²)`, with value `∞` for an essentially unbounded field. -/
def supNorm (v : Plane → Plane) : ℝ≥0∞ := eLpNorm v ⊤ volume

/-- The field is smooth and bounded together with all its derivatives. -/
def SmoothWithBoundedDerivatives (v : Plane → Plane) : Prop :=
  ContDiff ℝ ∞ v ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m v x‖ ≤ C

/-- The divergence vanishes in the sense of distributions. -/
def WeaklyDivergenceFree (v : Plane → Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, fderiv ℝ φ x (v x) = 0

/-- `w` is the vorticity of `v` in the sense of distributions:
`∫ v · ∇^⊥φ = -∫ w φ` for every test function `φ`. -/
def HasWeakVorticity (v : Plane → Plane) (w : Plane → ℝ) : Prop :=
  LocallyIntegrable w volume ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪v x, perp (gradient φ x)⟫_ℝ = -∫ x, w x * φ x

/-! ### The canonical pressure -/

/-- `p` is the canonical pressure `∑ RᵢRⱼ(vᵢvⱼ)` of the velocity `v`, up to a constant.

For a bounded field `v` the double Riesz transforms are defined by duality: `RᵢRⱼ = -∂ᵢ∂ⱼΔ⁻¹`, so
`∫ p g = -∑ ∫ vᵢvⱼ ∂ᵢ∂ⱼN` for every test function `g = ΔN` with mean zero, where `N` is the
potential of `g` whose second derivatives are integrable. This determines `p` up to a constant, and
it excludes a uniform pressure gradient. -/
def IsCanonicalPressure (v : Plane → Plane) (p : Plane → ℝ) : Prop :=
  LocallyIntegrable p volume ∧
    ∀ N : Plane → ℝ, ContDiff ℝ ∞ N → HasCompactSupport (Δ N) → ∫ x, Δ N x = 0 →
      (∀ i j, Integrable (secondPartial i j N) volume) →
      ∫ x, p x * Δ N x = -∑ i, ∑ j, ∫ x, v x i * v x j * secondPartial i j N x

/-! ### Solutions of the Euler equations -/

/-- A smooth solution of the Euler equations
`∂ₜu + (u·∇)u = -∇p`, `div u = 0` on the plane, here for all real times. The pressure is not
required to be the canonical one here, `theorem_1_1_euler` and `proposition_4_2` add this. -/
structure IsSmoothEulerSolution (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ) : Prop where
  smooth_velocity : ContDiff ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2)
  smooth_pressure : ContDiff ℝ ∞ (fun z : ℝ × Plane => p z.1 z.2)
  momentum : ∀ t x, deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) = -gradient (p t) x
  divergence_free : ∀ t x, divergence (u t) x = 0

/-- The class of solutions of the Euler equations in Section 1.1 of the paper: solutions in the
sense of distributions for positive times with the canonical pressure, whose velocity and vorticity
are bounded on bounded time intervals and which attain the initial velocity in `L¹_loc`. As usual
for distributions, all conditions hold for almost every time. -/
structure IsBoundedEulerSolution (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) : Prop where
  measurable : AEStronglyMeasurable (fun z : ℝ × Plane => u z.1 z.2)
    ((volume.restrict (Ioi (0 : ℝ))).prod volume)
  velocity_bounded : ∀ T : ℝ, ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x, ‖u t x‖ ≤ M
  divergence_free : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), WeaklyDivergenceFree (u t)
  vorticity_bounded : ∀ T : ℝ, ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
    ∃ w : Plane → ℝ, HasWeakVorticity (u t) w ∧ ∀ᵐ x, |w x| ≤ M
  data_locallyIntegrable : LocallyIntegrable u₀ volume
  initial : ∀ R : ℝ, Tendsto (fun t => ∫ x in Metric.closedBall (0 : Plane) R, ‖u t x - u₀ x‖)
    (𝓝[>] (0 : ℝ) ⊓ ae volume) (𝓝 0)
  equation : ∃ p : ℝ → Plane → ℝ,
    LocallyIntegrable (fun z : ℝ × Plane => p z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), IsCanonicalPressure (u t) (p t)) ∧
    ∀ ψ : ℝ × Plane → Plane, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi (0 : ℝ) ×ˢ univ →
      ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
        (⟪u z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
          + ⟪u z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (u z.1 z.2)⟫_ℝ
          + p z.1 z.2 * divergence (fun y => ψ (z.1, y)) z.2) = 0

/-- A weak solution of the Euler equations with finite energy, as in Section 1.2 of the paper:
`u ∈ C([0,∞); L²)` is divergence free, `u(0) = u₀`, and the integral identity holds for all
divergence-free test fields on `[0,∞) × ℝ²`. -/
structure IsWeakEulerSolution (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) : Prop where
  measurable : AEStronglyMeasurable (fun z : ℝ × Plane => u z.1 z.2)
    ((volume.restrict (Ioi (0 : ℝ))).prod volume)
  memLp : ∀ t, 0 ≤ t → MemLp (u t) 2 volume
  continuous : ∀ t, 0 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => u s x - u t x) 2 volume) (𝓝[Ici (0 : ℝ)] t) (𝓝 0)
  divergence_free : ∀ t, 0 ≤ t → WeaklyDivergenceFree (u t)
  initial : u 0 =ᵐ[volume] u₀
  equation : ∀ ψ : ℝ × Plane → Plane, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ t, 0 ≤ t → ∀ x, divergence (fun y => ψ (t, y)) x = 0) →
    (∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
        (⟪u z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
          + ⟪u z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (u z.1 z.2)⟫_ℝ))
      + ∫ x, ⟪u₀ x, ψ (0, x)⟫_ℝ = 0

/-! ### Mild solutions of the Navier--Stokes equations -/

/-- The heat kernel `(4πt)⁻¹ exp(-|x|²/(4t))` of the plane. -/
def heatKernel (t : ℝ) (x : Plane) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The kernel of `∂ₗ e^{tΔ} Pⱼₖ`, where `P` is the projection onto divergence-free fields:
`δⱼₖ ∂ₗG_t + ∫_t^∞ ∂ₗ∂ⱼ∂ₖG_s ds` (Gallay, equation (2.13)). -/
def oseenKernel (j k l : Fin 2) (t : ℝ) (x : Plane) : ℝ :=
  (if j = k then fderiv ℝ (heatKernel t) x (basisVec l) else 0) +
    ∫ s in Ioi t, iteratedFDeriv ℝ 3 (heatKernel s) x ![basisVec l, basisVec j, basisVec k]

/-- The data space of Section 1.1: divergence-free, bounded and uniformly continuous fields. -/
structure IsBUCDivergenceFree (v : Plane → Plane) : Prop where
  uniformContinuous : UniformContinuous v
  bounded : ∃ M : ℝ, ∀ x, ‖v x‖ ≤ M
  divergence_free : WeaklyDivergenceFree v

/-- A global mild solution of the Navier--Stokes equations with viscosity `ν > 0`: a continuous
function of time with values in the divergence-free, bounded, uniformly continuous fields that
satisfies
`u(t) = e^{νtΔ}u₀ - ∫₀ᵗ ∇·e^{ν(t-s)Δ}P(u(s) ⊗ u(s)) ds`. -/
structure IsMildSolution (ν : ℝ) (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) : Prop where
  initial : u 0 = u₀
  mem_space : ∀ t, 0 ≤ t → IsBUCDivergenceFree (u t)
  continuous : ∀ t, 0 ≤ t → TendstoUniformly u (u t) (𝓝[Ici (0 : ℝ)] t)
  integral_equation : ∀ t, 0 < t → ∀ x j,
    u t x j = (∫ y, heatKernel (ν * t) (x - y) * u₀ y j)
      - ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - y) * (u s y k * u s y l)

/-- The notion of solution of Section 1.1 for the viscosity `ν ≥ 0`: a mild solution for `ν > 0`,
and a distributional solution with bounded velocity and vorticity for `ν = 0`. -/
def IsSolution (ν : ℝ) (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) : Prop :=
  (0 < ν ∧ IsMildSolution ν u₀ u) ∨ (ν = 0 ∧ IsBoundedEulerSolution u₀ u)

/-- `u` is *the* solution with viscosity `ν` and data `u₀`: it is a solution, it is continuous on
`[0,∞) × ℝ²` with `u(0) = u₀`, and every solution with these data agrees with it almost everywhere.
By the continuity the values of `u` are determined at every single time `t ≥ 0`. -/
def IsTheSolution (ν : ℝ) (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) : Prop :=
  IsSolution ν u₀ u ∧ u 0 = u₀ ∧
    ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ici (0 : ℝ) ×ˢ univ) ∧
    ∀ v, IsSolution ν u₀ v → ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), v t =ᵐ[volume] u t

/-! ### The nested vortices of Section 4 -/

/-- A cutoff function `g` as in Section 4: smooth, with values in `[0,1]`, equal to one up to `3/2`
and equal to zero from `2` on. -/
structure Cutoff where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  nonneg : ∀ s, 0 ≤ toFun s
  le_one : ∀ s, toFun s ≤ 1
  eq_one : ∀ s, s ≤ 3 / 2 → toFun s = 1
  eq_zero : ∀ s, 2 ≤ s → toFun s = 0

/-- The vortex `V_j(y) = ℓ_j⁻¹ g(|y|/ℓ_j) y^⊥` of radius `ℓ_j = 9^j`. -/
def vortex (g : Cutoff) (j : ℕ) (y : Plane) : Plane :=
  ((9 : ℝ) ^ j)⁻¹ • g.toFun (‖y‖ / 9 ^ j) • perp y

/-- The angular speed `Ω_j = ∑_{i=j}^J ℓ_i⁻¹`. -/
def angularSpeed (J j : ℕ) : ℝ := ∑ i ∈ Finset.Icc j J, ((9 : ℝ) ^ i)⁻¹

/-- The angle `θ_j(t) = jπ + Ω_j t`. -/
def angle (J j : ℕ) (t : ℝ) : ℝ := j * Real.pi + angularSpeed J j * t

/-- The centre `X_j(t) = ∑_{j < i ≤ J} ℓ_i e(θ_i(t))` of the vortex of level `j`. So `X_J = 0` and
`X_{j-1} = X_j + ℓ_j e(θ_j)`. -/
def centre (J j : ℕ) (t : ℝ) : Plane :=
  ∑ i ∈ Finset.Ioc j J, ((9 : ℝ) ^ i) • unitVec (angle J i t)

/-- The nested flow `u^J(x,t) = ∑_{j=1}^J V_j(x - X_j(t))`. -/
def nestedFlow (g : Cutoff) (J : ℕ) (t : ℝ) (x : Plane) : Plane :=
  ∑ j ∈ Finset.Icc 1 J, vortex g j (x - centre J j t)

/-- The time `T_J = π 9^J` at which all angles agree modulo `2π`. -/
def alignTime (J : ℕ) : ℝ := Real.pi * 9 ^ J

/-! ### Published theorems that the viscous results take as hypotheses

None of the following is an axiom. Each definition is a proposition, and a theorem that needs it
takes it as an explicit hypothesis. The results for the Euler equations use none of them.
[Ga] is Th. Gallay, *Infinite energy solutions of the two-dimensional Navier--Stokes equations*,
Ann. Fac. Sci. Toulouse Math. 26 (2017), 979--1027, arXiv:1411.5156. -/

/-- [Ga, Theorem 1.1], due to Giga--Matsui--Sawada and Sawada--Taniuchi: for `ν > 0` and data in
the space of bounded, uniformly continuous, divergence-free fields there is exactly one global mild
solution. -/
def GlobalMildSolutions : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Plane → Plane, IsBUCDivergenceFree u₀ →
    ∃ u : ℝ → Plane → Plane, IsMildSolution ν u₀ u ∧
      ∀ v : ℝ → Plane → Plane, IsMildSolution ν u₀ v → ∀ t, 0 ≤ t → v t = u t

/-- [Ga, estimate (1.13)]: with a universal constant `K`,
`‖u(t)‖_∞ ≤ K ‖u₀‖_∞ (1 + ‖u₀‖_∞² t / ν)` for every global mild solution. -/
def LinearVelocityBound : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ ν : ℝ, 0 < ν → ∀ (u₀ : Plane → Plane) (u : ℝ → Plane → Plane),
    IsBUCDivergenceFree u₀ → IsMildSolution ν u₀ u →
      ∀ M : ℝ, (∀ x, ‖u₀ x‖ ≤ M) → ∀ t, 0 ≤ t → ∀ x, ‖u t x‖ ≤ K * M * (1 + M ^ 2 * t / ν)

/-- [Ga, Remark 2.6], see Giga--Inui--Matsui and Giga--Matsui--Sawada: for `ν > 0` a mild solution
is smooth for positive times and solves the Navier--Stokes equations in the classical sense, with
the canonical pressure `p = ∑ RᵢRⱼ(uᵢuⱼ)` of [Ga, (2.6)]. The pressure is determined up to a
function of time. -/
def SmoothMildSolutions : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (u₀ : Plane → Plane) (u : ℝ → Plane → Plane),
    IsBUCDivergenceFree u₀ → IsMildSolution ν u₀ u →
    ∃ p : ℝ → Plane → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => p z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      (∀ t, 0 < t → IsCanonicalPressure (u t) (p t)) ∧
      (∀ t, 0 < t → ∀ x, deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)
        = ν • Δ (u t) x - gradient (p t) x) ∧
      (∀ t, 0 < t → ∀ x, divergence (u t) x = 0)

/-- [Ga, estimate (2.20)], the parabolic maximum principle for the vorticity equation: the maximum
of the vorticity of a mild solution does not exceed its initial value. Here the data are smooth and
bounded together with all their derivatives. -/
def VorticityMaximumPrinciple : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (u₀ : Plane → Plane) (u : ℝ → Plane → Plane),
    SmoothWithBoundedDerivatives u₀ → IsBUCDivergenceFree u₀ → IsMildSolution ν u₀ u →
      ∀ W : ℝ, (∀ x, |vorticity u₀ x| ≤ W) → ∀ t, 0 < t → ∀ x, |vorticity (u t) x| ≤ W

/-! ### The numbered results -/

/-- **Theorem 1.1** for every `ν ≥ 0`. The initial velocity has infinite energy. The hypotheses are
the published theorems `GlobalMildSolutions`, `LinearVelocityBound`, `SmoothMildSolutions` and
`VorticityMaximumPrinciple`, which are used for `ν > 0`. -/
theorem theorem_1_1 (hG : GlobalMildSolutions) (hB : LinearVelocityBound)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ u₀ : Plane → Plane, SmoothWithBoundedDerivatives u₀ ∧
      (∀ x, divergence u₀ x = 0) ∧ ¬ MemLp u₀ 2 volume ∧
      ∃ u : ℝ → Plane → Plane, IsTheSolution ν u₀ u ∧
        ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) := by
  sorry

/-- **Theorem 1.1 for the Euler equations**, without hypotheses. The solution is smooth, and the
growth of its maximal speed is exactly logarithmic. -/
theorem theorem_1_1_euler :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ),
      SmoothWithBoundedDerivatives (u 0) ∧ ¬ MemLp (u 0) 2 volume ∧ IsSmoothEulerSolution u p ∧
      (∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t)) ∧ IsTheSolution 0 (u 0) u ∧
      ∀ t, 0 ≤ t → ENNReal.ofReal (c * Real.log (2 + t)) ≤ supNorm (u t) ∧
        supNorm (u t) ≤ ENNReal.ofReal (C * Real.log (2 + t)) := by
  sorry

/-- **Corollary 1.2** for every `ε > 0`, without other hypotheses. -/
theorem corollary_1_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧ (∀ x, divergence u₀ x = 0) ∧
      supNorm u₀ ≤ ENNReal.ofReal ε ∧
      ∃ (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ), IsSmoothEulerSolution u p ∧ u 0 = u₀ ∧
        IsTheSolution 0 u₀ u ∧ ∃ t ∈ Ioo 0 ε, ENNReal.ofReal ε⁻¹ ≤ supNorm (u t) := by
  sorry

/-- **Theorem 1.3** for every `K ≥ 1` and every `ν ≥ 0`. The inequality (1.3) with the constant `K`
fails at the time `T` for every radius `0 < R ≤ cT`. The bounds `B m` of the initial derivatives do
not depend on `T`. The hypotheses are the published theorems `GlobalMildSolutions`,
`SmoothMildSolutions` and `VorticityMaximumPrinciple`, which are used for `ν > 0`. -/
theorem theorem_1_3 (hG : GlobalMildSolutions) (hS : SmoothMildSolutions)
    (hP : VorticityMaximumPrinciple) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 ≤ ν → ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        (∀ x, divergence u₀ x = 0) ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm u₀ ∧ supNorm u₀ ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ B m) ∧
        (ν = 0 → ∃ x, 1 / 200 ≤ |vorticity u₀ x|) ∧
        ∃ u : ℝ → Plane → Plane, IsTheSolution ν u₀ u ∧
          ∀ R : ℝ, 0 < R → R ≤ c * T →
            ¬ ∀ x, (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2
              ≤ K * (supNorm u₀).toReal ^ 2 := by
  sorry

/-- **Theorem 1.3 for the Euler equations**, for every `K ≥ 1`, without other hypotheses. -/
theorem theorem_1_3_euler {K : ℝ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        (∀ x, divergence u₀ x = 0) ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm u₀ ∧ supNorm u₀ ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ B m) ∧
        (∃ x, 1 / 200 ≤ |vorticity u₀ x|) ∧
        ∃ u : ℝ → Plane → Plane, IsTheSolution 0 u₀ u ∧
          ∀ R : ℝ, 0 < R → R ≤ c * T →
            ¬ ∀ x, (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2
              ≤ K * (supNorm u₀).toReal ^ 2 := by
  sorry

/-- **Theorem 1.4**, without hypotheses. The last conjunct is the first sentence of the paragraph
"Smooth solutions" after the theorem. The fields `u` and `v J` vanish outside one fixed disc. -/
theorem theorem_1_4 :
    ∃ (u₀ : Plane → Plane) (u : ℝ → Plane → Plane) (Y : ℝ → Plane)
      (v : ℕ → ℝ → Plane → Plane) (p : ℕ → ℝ → Plane → ℝ) (ρ : ℝ),
      Continuous u₀ ∧ HasCompactSupport u₀ ∧ WeaklyDivergenceFree u₀ ∧
      IsWeakEulerSolution u₀ u ∧ (∀ t x, ρ < ‖x‖ → u t x = 0) ∧
      -- (1)
      Continuous Y ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) {z | z.2 ≠ Y z.1} ∧
      (∀ t, 0 ≤ t → 1 / 2 * ∫ x, ‖u t x‖ ^ 2 = 1 / 2 * ∫ x, ‖u₀ x‖ ^ 2) ∧
      (∃ w : ℝ → Plane → ℝ, (∀ t, 0 ≤ t → HasWeakVorticity (u t) (w t)) ∧
        ∀ q : ℝ, 1 ≤ q → q < 2 → ∃ C : ℝ, ∀ t, 0 ≤ t →
          eLpNorm (w t) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C) ∧
      -- (2)
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ r : ℝ, 0 < r →
        eLpNorm (u t) ⊤ (volume.restrict (Metric.ball (Y t) r)) = ⊤) ∧
      -- (3)
      (∀ J, 1 ≤ J → IsSmoothEulerSolution (v J) (p J) ∧ ∀ t x, ρ < ‖x‖ → v J t x = 0) ∧
      TendstoUniformly (fun J => v J 0) u₀ atTop ∧
      Tendsto (fun J => ⨆ t : Ici (0 : ℝ), eLpNorm (fun x => v J t x - u t x) 2 volume)
        atTop (𝓝 0) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun J => supNorm (v J t)) atTop (𝓝 ⊤) := by
  sorry

/-- **Proposition 4.2** for every cutoff function `g` of Section 4, without other hypotheses. -/
theorem proposition_4_2 (g : Cutoff) :
    -- (1)
    (∀ J : ℕ, 1 ≤ J → ∃ p : ℝ → Plane → ℝ, IsSmoothEulerSolution (nestedFlow g J) p ∧
      (∀ t, IsCanonicalPressure (nestedFlow g J t) (p t)) ∧
      ∀ t x, 2 * 9 ^ J < ‖x‖ → nestedFlow g J t x = 0 ∧ p t x = 0) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, ∀ (J : ℕ) (t : ℝ) (x : Plane),
      ‖iteratedFDeriv ℝ m (nestedFlow g J t) x‖ ≤ C) ∧
    -- (2)
    (∀ (J : ℕ) (t : ℝ), 0 ≤ t → ∀ x, ‖nestedFlow g J t x‖ ≤
      27 / 8 + 9 / 8 * ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * t)) ∧
    (∀ J : ℕ, supNorm (nestedFlow g J 0) < 4) ∧
    (∃ C : ℝ, ∀ (J : ℕ) (t : ℝ), 0 ≤ t → ∀ x, ‖nestedFlow g J t x‖ ≤ C * Real.log (2 + t)) ∧
    -- (3)
    (∀ J : ℕ, (J : ℝ) ≤ ‖nestedFlow g J (alignTime J) (centre J 0 (alignTime J))‖) ∧
    (∀ (J : ℕ) (t : ℝ), |t - alignTime J| ≤ 1 →
      1 / 2 * (J : ℝ) ≤ ‖nestedFlow g J t (centre J 0 t)‖) := by
  sorry

/-- **Proposition 5.1** for every cutoff function `g` of Section 4. The hypotheses are the published
theorems `GlobalMildSolutions`, `SmoothMildSolutions` and `VorticityMaximumPrinciple`. -/
theorem proposition_5_1 (g : Cutoff) (hG : GlobalMildSolutions)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ J : ℕ in atTop, ∀ ν : ℝ, 0 < ν → ν ≤ δ / alignTime J ^ 2 →
      ∃ u : ℝ → Plane → Plane, IsTheSolution ν (nestedFlow g J 0) u ∧
        ∀ t ∈ Icc (alignTime J) (alignTime J + 1),
          1 / 3 * (J : ℝ) ≤ ‖u t (centre J 0 t)‖ := by
  sorry

end NestedVortices
