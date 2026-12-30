-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Basic

/-!
# Calculus in the plane, and the profile of one vortex
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-! ### Coordinates -/

lemma eq_sum_basisVec (x : Plane) : x = x 0 • basisVec 0 + x 1 • basisVec 1 := by
  ext i; fin_cases i <;> simp [basisVec]

@[simp] lemma basisVec_zero_zero : basisVec 0 0 = 1 := by simp [basisVec]
@[simp] lemma basisVec_zero_one : basisVec 0 1 = 0 := by simp [basisVec]
@[simp] lemma basisVec_one_zero : basisVec 1 0 = 0 := by simp [basisVec]
@[simp] lemma basisVec_one_one : basisVec 1 1 = 1 := by simp [basisVec]

@[simp] lemma norm_basisVec (i : Fin 2) : ‖basisVec i‖ = 1 := by simp [basisVec]

lemma norm_apply_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma gradient_apply (f : Plane → ℝ) (x : Plane) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (basisVec i) := by
  rw [← inner_gradient_left, inner_eq]; fin_cases i <;> simp

lemma fderiv_eq_inner_gradient (f : Plane → ℝ) (x v : Plane) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := inner_gradient_left.symm

lemma gradient_eq_of_hasFDerivAt {f : Plane → ℝ} {x y : Plane} {L : Plane →L[ℝ] ℝ}
    (h : HasFDerivAt f L x) (hL : ∀ v, L v = ⟪y, v⟫_ℝ) : gradient f x = y := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, h.fderiv, hL]

lemma norm_gradient (f : Plane → ℝ) (x : Plane) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

lemma contDiff_gradient {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  unfold gradient
  exact (toDual ℝ Plane).symm.contDiff.comp (hf.fderiv_right (by simp))

/-- The Laplacian in coordinates. -/
lemma laplacian_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    (hf : ContDiff ℝ 2 f) (x : Plane) :
    Δ f x = ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x (basisVec i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have h : HasFDerivAt (fun y => fderiv ℝ f y (basisVec i))
      ((ContinuousLinearMap.apply ℝ F (basisVec i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ F (basisVec i)).hasFDerivAt.comp x hd.hasFDerivAt
  rw [h.fderiv]
  simp [basisVec]

lemma laplacian_eq_sum_secondPartial {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x : Plane) :
    Δ f x = ∑ i, secondPartial i i f x := laplacian_eq_sum hf x

/-! ### Integration by parts -/

/-- The integral of the derivative of a compactly supported function in one direction vanishes. -/
lemma integral_fderiv_apply_eq_zero {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Plane) : ∫ x, fderiv ℝ f x v = 0 := by
  have hcf : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsf : HasCompactSupport fun x => fderiv ℝ f x v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
    (f := fun _ => (1 : ℝ)) (g := f) (v := v) (by simp)
    (by simpa using hcf.integrable_of_hasCompactSupport hsf)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hf.differentiable (by norm_num)) x)
  simpa using h

/-- The integral of the divergence of a compactly supported field vanishes. -/
lemma integral_divergence_eq_zero {Z : Plane → Plane} (hZ : ContDiff ℝ 1 Z)
    (hc : HasCompactSupport Z) : ∫ x, divergence Z x = 0 := by
  have hcoord : ∀ i : Fin 2, ∀ x v, fderiv ℝ (fun y => Z y i) x v = fderiv ℝ Z x v i := by
    intro i x v
    have hd := (hZ.differentiable (by norm_num) x).hasFDerivAt
    have h : HasFDerivAt (fun y => Z y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp (fderiv ℝ Z x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp x hd
    rw [h.fderiv]; rfl
  have hC : ∀ i : Fin 2, ContDiff ℝ 1 fun y => Z y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hZ
  have hS : ∀ i : Fin 2, HasCompactSupport fun y => Z y i := fun i =>
    hc.comp_left (g := fun z : Plane => z i) rfl
  have hI : ∀ i : Fin 2, Integrable (fun x => fderiv ℝ Z x (basisVec i) i) := fun i => by
    simp_rw [← hcoord]
    exact (((hC i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hS i).fderiv_apply (𝕜 := ℝ) _)
  unfold divergence
  rw [integral_add (hI 0) (hI 1)]
  simp_rw [← hcoord]
  rw [integral_fderiv_apply_eq_zero (hC 0) (hS 0), integral_fderiv_apply_eq_zero (hC 1) (hS 1),
    add_zero]

lemma divergence_smul {f : Plane → ℝ} {v : Plane → Plane} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => f y • v y) x = fderiv ℝ f x (v x) + f x * divergence v x := by
  unfold divergence
  have hs : HasFDerivAt (fun y => f y • v y) _ x := hf.hasFDerivAt.smul hv.hasFDerivAt
  rw [hs.fderiv]
  have h : fderiv ℝ f x (v x) =
      v x 0 * fderiv ℝ f x (basisVec 0) + v x 1 * fderiv ℝ f x (basisVec 1) := by
    conv_lhs => rw [eq_sum_basisVec (v x)]
    simp [map_add, map_smul]
  rw [h]; simp; ring

lemma divergence_congr {v w : Plane → Plane} {x : Plane} (h : v =ᶠ[𝓝 x] w) :
    divergence v x = divergence w x := by
  unfold divergence; rw [h.fderiv_eq]

/-! ### Slices of functions of time and space -/

lemma hasFDerivAt_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    {t : ℝ} {x : Plane} (h : DifferentiableAt ℝ G (t, x)) :
    HasFDerivAt (fun y => G (t, y)) ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane))
      x :=
  HasFDerivAt.comp x h.hasFDerivAt (hasFDerivAt_prodMk_right t x)

lemma fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    {t : ℝ} {x : Plane} (h : DifferentiableAt ℝ G (t, x)) (v : Plane) :
    fderiv ℝ (fun y => G (t, y)) x v = fderiv ℝ G (t, x) (0, v) := by
  rw [(hasFDerivAt_slice h).fderiv]; simp

lemma hasDerivAt_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    {t : ℝ} {x : Plane} (h : DifferentiableAt ℝ G (t, x)) :
    HasDerivAt (fun s => G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma contDiff_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × Plane → F}
    {n : WithTop ℕ∞} (h : ContDiff ℝ n G) (t : ℝ) : ContDiff ℝ n fun y => G (t, y) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-! ### Fields with a stream function -/

lemma fderiv_apply_coord {v : Plane → Plane} {x : Plane} (hv : DifferentiableAt ℝ v x) (w : Plane)
    (i : Fin 2) : fderiv ℝ v x w i = fderiv ℝ (fun y => v y i) x w := by
  have h : HasFDerivAt (fun y => v y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp x hv.hasFDerivAt
  rw [h.fderiv]; rfl

lemma secondPartial_comm {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 2) (x : Plane) :
    secondPartial i j f x = secondPartial j i f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have h : ∀ i j : Fin 2, secondPartial i j f x
      = fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec j) := by
    intro i j
    have h : HasFDerivAt (fun y => fderiv ℝ f y (basisVec j))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x hd.hasFDerivAt
    rw [secondPartial, h.fderiv]; rfl
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- A field with a stream function is divergence free. -/
lemma divergence_perp_gradient {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    divergence (fun y => perp (gradient f y)) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y => perp (gradient f y)) x :=
    ((perpL.contDiff.comp (contDiff_gradient hf)).differentiable (by simp)) x
  unfold divergence
  rw [fderiv_apply_coord hd, fderiv_apply_coord hd]
  simp only [perp_apply_zero, perp_apply_one, gradient_apply]
  rw [show (fun y => -fderiv ℝ f y (basisVec 1)) = -fun y => fderiv ℝ f y (basisVec 1) from rfl,
    fderiv_neg]
  have h := secondPartial_comm (hf.of_le two_le_infty) 0 1 x
  unfold secondPartial at h
  simp [h]

/-! ### The supremum norm of a continuous field -/

lemma ofReal_norm_le_supNorm {v : Plane → Plane} (hv : Continuous v) (x : Plane) :
    ENNReal.ofReal ‖v x‖ ≤ supNorm v := by
  unfold supNorm
  rw [eLpNorm_exponent_top hv.aestronglyMeasurable, ofReal_norm]
  by_contra hlt
  rw [not_le] at hlt
  have hopen : IsOpen {y | eLpNormEssSup v volume < ‖v y‖ₑ} :=
    isOpen_lt continuous_const hv.eNorm
  have hpos : 0 < volume {y | eLpNormEssSup v volume < ‖v y‖ₑ} := hopen.measure_pos _ ⟨x, hlt⟩
  have hnull : volume {y | eLpNormEssSup v volume < ‖v y‖ₑ} = 0 := meas_eLpNormEssSup_lt
  exact hpos.ne' hnull

lemma supNorm_le_ofReal {v : Plane → Plane} (hv : Continuous v) {M : ℝ} (h : ∀ x, ‖v x‖ ≤ M) :
    supNorm v ≤ ENNReal.ofReal M := by
  unfold supNorm
  rw [eLpNorm_exponent_top hv.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ h)

/-! ### The profile of one vortex as a smooth function of the square of the radius -/

/-- The profile `σ ↦ g(√σ)`. -/
def sqProfile (g : Cutoff) (σ : ℝ) : ℝ := g.toFun (Real.sqrt σ)

lemma sqProfile_nonneg (g : Cutoff) (σ : ℝ) : 0 ≤ sqProfile g σ := g.nonneg _

lemma sqProfile_le_one (g : Cutoff) (σ : ℝ) : sqProfile g σ ≤ 1 := g.le_one _

lemma sqProfile_eq_one (g : Cutoff) {σ : ℝ} (h : σ ≤ 9 / 4) : sqProfile g σ = 1 := by
  refine g.eq_one _ ?_
  calc Real.sqrt σ ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 3 / 2 := Real.sqrt_sq (by norm_num)

lemma sqProfile_eq_zero (g : Cutoff) {σ : ℝ} (h : 4 ≤ σ) : sqProfile g σ = 0 := by
  refine g.eq_zero _ ?_
  calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt σ := Real.sqrt_le_sqrt (by linarith)

lemma contDiff_sqProfile (g : Cutoff) : ContDiff ℝ ∞ (sqProfile g) := by
  rw [contDiff_iff_contDiffAt]
  intro σ
  rcases lt_or_ge σ (9 / 4) with h | h
  · have : sqProfile g =ᶠ[𝓝 σ] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with τ hτ using sqProfile_eq_one g (le_of_lt hτ)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact g.smooth.contDiffAt.comp σ (Real.contDiffAt_sqrt (by linarith))

lemma sqProfile_norm_sq (g : Cutoff) (y : Plane) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    sqProfile g (‖y‖ ^ 2 / ℓ ^ 2) = g.toFun (‖y‖ / ℓ) := by
  unfold sqProfile
  rw [← div_pow, Real.sqrt_sq (by positivity)]

lemma scaledVortex_eq_sqProfile (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Plane) :
    scaledVortex g A ℓ y = (A * sqProfile g (‖y‖ ^ 2 / ℓ ^ 2)) • perp y := by
  rw [sqProfile_norm_sq g y hℓ, scaledVortex, smul_smul]

theorem contDiff_scaledVortex (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (scaledVortex g A ℓ) := by
  rw [show scaledVortex g A ℓ = fun y => (A * sqProfile g (‖y‖ ^ 2 / ℓ ^ 2)) • perpL y from
    funext fun y => scaledVortex_eq_sqProfile g A hℓ y]
  exact (contDiff_const.mul ((contDiff_sqProfile g).comp
    ((contDiff_norm_sq ℝ).div_const _))).smul perpL.contDiff

lemma hasCompactSupport_of_norm {F : Type*} [Zero F] {f : Plane → F} {r : ℝ}
    (h : ∀ x, r < ‖x‖ → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) r) fun x hx => h x ?_
  simpa using hx

lemma hasCompactSupport_scaledVortex (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasCompactSupport (scaledVortex g A ℓ) :=
  hasCompactSupport_of_norm (r := 2 * ℓ) fun _ hx => scaledVortex_of_ge g A hℓ hx.le

lemma norm_scaledVortex_le (g : Cutoff) {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (_hℓ : 0 < ℓ) (y : Plane) :
    ‖scaledVortex g A ℓ y‖ ≤ A * ‖y‖ := by
  rw [scaledVortex, norm_smul, norm_smul, norm_perp, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (g.nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (g.le_one _)) hA

lemma norm_scaledVortex_le_two (g : Cutoff) {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (y : Plane) : ‖scaledVortex g A ℓ y‖ ≤ 2 * (A * ℓ) := by
  rcases le_or_gt (2 * ℓ) ‖y‖ with h | h
  · rw [scaledVortex_of_ge g A hℓ h, norm_zero]; positivity
  · nlinarith [norm_scaledVortex_le g hA hℓ y, mul_le_mul_of_nonneg_left h.le hA]

/-- Every vortex is a rescaled copy of the vortex of radius one. -/
lemma scaledVortex_eq_unit (g : Cutoff) (A : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Plane) :
    scaledVortex g A ℓ y = (A * ℓ) • scaledVortex g 1 1 (ℓ⁻¹ • y) := by
  have h : ‖ℓ⁻¹ • y‖ / 1 = ‖y‖ / ℓ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_one, div_eq_inv_mul]
  rw [scaledVortex, scaledVortex, h, perp_smul, one_smul, smul_smul, smul_smul, smul_smul]
  congr 1; field_simp

theorem exists_iteratedFDeriv_unit_le (g : Cutoff) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ m (scaledVortex g 1 1) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_scaledVortex g 1 one_pos).iteratedFDeriv
    (𝕜 := ℝ) m).exists_bound_of_continuous
      ((contDiff_scaledVortex g 1 one_pos).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- Bounds of the derivatives of a vortex by those of the vortex of radius one. -/
theorem norm_iteratedFDeriv_scaledVortex_le {g : Cutoff} {m : ℕ} {C : ℝ}
    (hC : ∀ y, ‖iteratedFDeriv ℝ m (scaledVortex g 1 1) y‖ ≤ C) {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (y : Plane) :
    ‖iteratedFDeriv ℝ m (scaledVortex g A ℓ) y‖ ≤ A * ℓ * (ℓ⁻¹ ^ m * C) := by
  have hu : ContDiff ℝ m (scaledVortex g 1 1) :=
    (contDiff_scaledVortex g 1 one_pos).of_le (by exact_mod_cast le_top)
  have hv : ContDiff ℝ m fun y : Plane => scaledVortex g 1 1 (ℓ⁻¹ • y) :=
    hu.comp (contDiff_const_smul _)
  rw [show scaledVortex g A ℓ = fun y => (A * ℓ) • scaledVortex g 1 1 (ℓ⁻¹ • y) from
    funext fun y => scaledVortex_eq_unit g A hℓ y,
    iteratedFDeriv_const_smul_apply' hv.contDiffAt, iteratedFDeriv_comp_const_smul _ hu]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ A * ℓ),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ℓ⁻¹ ^ m)]
  gcongr
  exact hC _

end NestedVortices
