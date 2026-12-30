-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Defs

/-!
# Rotations, compactly supported solutions, and the general hierarchy of nested vortices
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

@[simp] lemma perp_apply_zero (x : Plane) : perp x 0 = -x 1 := by simp [perp]

@[simp] lemma perp_apply_one (x : Plane) : perp x 1 = x 0 := by simp [perp]

@[simp] lemma unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by simp [unitVec]

@[simp] lemma unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by simp [unitVec]

/-- `x ↦ x^⊥` as a continuous linear map. -/
def perpL : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := perp
      map_add' := fun x y => by ext i; fin_cases i <;> simp [perp, add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [perp] }

@[simp] lemma perpL_apply (x : Plane) : perpL x = perp x := rfl

lemma perp_add (x y : Plane) : perp (x + y) = perp x + perp y := perpL.map_add x y

lemma perp_sub (x y : Plane) : perp (x - y) = perp x - perp y := perpL.map_sub x y

lemma perp_neg (x : Plane) : perp (-x) = -perp x := perpL.map_neg x

lemma perp_smul (c : ℝ) (x : Plane) : perp (c • x) = c • perp x := perpL.map_smul c x

@[simp] lemma perp_zero : perp 0 = 0 := perpL.map_zero

lemma perp_sum {ι : Type*} (s : Finset ι) (f : ι → Plane) :
    perp (∑ i ∈ s, f i) = ∑ i ∈ s, perp (f i) := map_sum perpL f s

@[simp] lemma perp_perp (x : Plane) : perp (perp x) = -x := by
  ext i; fin_cases i <;> simp

lemma inner_eq (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_sq_eq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

@[simp] lemma norm_perp (x : Plane) : ‖perp x‖ = ‖x‖ := by
  have h : ‖perp x‖ ^ 2 = ‖x‖ ^ 2 := by rw [norm_sq_eq, norm_sq_eq]; simp; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

@[simp] lemma inner_perp_self (x : Plane) : ⟪perp x, x⟫_ℝ = 0 := by
  rw [inner_eq]; simp; ring

@[simp] lemma inner_self_perp (x : Plane) : ⟪x, perp x⟫_ℝ = 0 := by
  rw [inner_eq]; simp; ring

@[simp] lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have h : ‖unitVec θ‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The rotation by the angle `θ`. -/
def rot (θ : ℝ) (x : Plane) : Plane := Real.cos θ • x + Real.sin θ • perp x

lemma rot_zero (x : Plane) : rot 0 x = x := by simp [rot]

lemma rot_unitVec (θ φ : ℝ) : rot θ (unitVec φ) = unitVec (φ + θ) := by
  ext i; fin_cases i <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring

lemma rot_add_angle (θ φ : ℝ) (x : Plane) : rot (θ + φ) x = rot θ (rot φ x) := by
  ext i; fin_cases i <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring

lemma rot_neg_rot (θ : ℝ) (x : Plane) : rot (-θ) (rot θ x) = x := by
  rw [← rot_add_angle]; simp [rot_zero]

lemma rot_rot_neg (θ : ℝ) (x : Plane) : rot θ (rot (-θ) x) = x := by
  rw [← rot_add_angle]; simp [rot_zero]

lemma rot_perp (θ : ℝ) (x : Plane) : rot θ (perp x) = perp (rot θ x) := by
  simp [rot, perp_add, perp_smul]

@[simp] lemma norm_rot (θ : ℝ) (x : Plane) : ‖rot θ x‖ = ‖x‖ := by
  have h : ‖rot θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [rot, PiLp.add_apply, PiLp.smul_apply, perp_apply_zero, perp_apply_one, smul_eq_mul]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The vortex `A g(|y|/ℓ) y^⊥` with angular speed `A` in its core and radius `ℓ`. -/
def scaledVortex (g : Cutoff) (A ℓ : ℝ) (y : Plane) : Plane := A • g.toFun (‖y‖ / ℓ) • perp y

lemma vortex_eq_scaledVortex (g : Cutoff) (j : ℕ) :
    vortex g j = scaledVortex g ((9 : ℝ) ^ j)⁻¹ (9 ^ j) := rfl

lemma scaledVortex_of_le (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {y : Plane}
    (hy : ‖y‖ ≤ 3 / 2 * ℓ) : scaledVortex g A ℓ y = A • perp y := by
  rw [scaledVortex, g.eq_one _ ((div_le_iff₀ hℓ).2 hy), one_smul]

lemma scaledVortex_of_ge (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {y : Plane}
    (hy : 2 * ℓ ≤ ‖y‖) : scaledVortex g A ℓ y = 0 := by
  rw [scaledVortex, g.eq_zero _ ((le_div_iff₀ hℓ).2 hy), zero_smul, smul_zero]

/-- A smooth solution of the Euler equations with a stream function, where the velocity, the
pressure and the stream function vanish outside the disc of radius `r` at all times. -/
structure CompactEuler (r : ℝ) (W : ℝ → Plane → Plane) (q φ : ℝ → Plane → ℝ) : Prop where
  solution : IsSmoothEulerSolution W q
  smooth_stream : ContDiff ℝ ∞ (fun z : ℝ × Plane => φ z.1 z.2)
  stream : ∀ t x, W t x = perp (gradient (φ t) x)
  support : ∀ t x, r < ‖x‖ → W t x = 0 ∧ q t x = 0 ∧ φ t x = 0

/-- The angle of level `i` in a hierarchy with `n` levels, angular speeds `A` and initial angles
`ϑ`. -/
def levelAngle (A ϑ : ℕ → ℝ) (n i : ℕ) (t : ℝ) : ℝ := ϑ i + (∑ k ∈ Finset.Icc i n, A k) * t

/-- The centre of level `j`. -/
def levelCentre (ℓ A ϑ : ℕ → ℝ) (n j : ℕ) (t : ℝ) : Plane :=
  ∑ i ∈ Finset.Ioc j n, ℓ i • unitVec (levelAngle A ϑ n i t)

/-- The sum of `n` nested vortices with radii `ℓ`, angular speeds `A` and initial angles `ϑ`. -/
def levelField (g : Cutoff) (ℓ A ϑ : ℕ → ℝ) (n : ℕ) (t : ℝ) (x : Plane) : Plane :=
  ∑ j ∈ Finset.Icc 1 n, scaledVortex g (A j) (ℓ j) (x - levelCentre ℓ A ϑ n j t)

lemma nestedFlow_eq_levelField (g : Cutoff) (J : ℕ) :
    nestedFlow g J = levelField g (fun j => 9 ^ j) (fun j => ((9 : ℝ) ^ j)⁻¹)
      (fun j => j * Real.pi) J := rfl

/-- There is a cutoff function as in Section 4. -/
lemma exists_cutoff : Nonempty Cutoff :=
  ⟨{ toFun := fun s => Real.smoothTransition (4 - 2 * s)
     smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
     nonneg := fun s => Real.smoothTransition.nonneg _
     le_one := fun s => Real.smoothTransition.le_one _
     eq_one := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
     eq_zero := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith) }⟩

end NestedVortices
