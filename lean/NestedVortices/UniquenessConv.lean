-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessDefs

/-!
# Convolution with a mollifier, and the momentum pairing in coordinates
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian Convolution

noncomputable section

namespace NestedVortices

/-- The partial derivative of `f` in the direction `i`. -/
def pd (i : Fin 2) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x (basisVec i)

/-- The convolution `K * f`. -/
def uconv (K f : Plane → ℝ) (x : Plane) : ℝ := ∫ y, K (x - y) * f y

/-- The momentum flux of a velocity `a` with the pressure `p` in the direction `i`, tested with
`φ`. -/
def flux (a : Plane → Plane) (p φ : Plane → ℝ) (i : Fin 2) : ℝ :=
  (∑ k, ∫ y, a y k * a y i * pd k φ y) + ∫ y, p y * pd i φ y

/-! ### Partial derivatives -/

lemma contDiff_pd {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasCompactSupport_pd {f : Plane → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (pd i f) :=
  hf.fderiv_apply (𝕜 := ℝ) (basisVec i)

lemma pd_eq_zero {f : Plane → ℝ} {z : Plane} {r : ℝ} (h : ∀ x, r < ‖x - z‖ → f x = 0)
    (i : Fin 2) {x : Plane} (hx : r < ‖x - z‖) : pd i f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
    have h2 : {y : Plane | r < ‖y - z‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx
    filter_upwards [h2] with y hy using h y hy
  unfold pd
  rw [h1.fderiv_eq]
  simp

lemma pd_mul {f h : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (i : Fin 2)
    (x : Plane) : pd i (fun y => f y * h y) x = f x * pd i h x + pd i f x * h x := by
  have h1 := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hh.differentiable (by simp) x).hasFDerivAt).fderiv
  have h2 : pd i (fun y => f y * h y) x
      = (f x • fderiv ℝ h x + h x • fderiv ℝ f x) (basisVec i) := by
    unfold pd
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (basisVec i)) h1
  rw [h2]
  change f x * pd i h x + h x * pd i f x = _
  ring

lemma pd_comp_sub {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (i : Fin 2) (x y : Plane) :
    pd i (fun w => ρ (x - w)) y = -pd i ρ (x - y) := by
  have h1 : HasFDerivAt (fun w : Plane => x - w) (-(ContinuousLinearMap.id ℝ Plane)) y :=
    (hasFDerivAt_id y).const_sub x
  have h2 := ((hρ.differentiable (by simp) (x - y)).hasFDerivAt.comp y h1).fderiv
  have h3 : pd i (fun w => ρ (x - w)) y
      = ((fderiv ℝ ρ (x - y)).comp (-(ContinuousLinearMap.id ℝ Plane))) (basisVec i) := by
    unfold pd
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (basisVec i)) h2
  rw [h3]
  change fderiv ℝ ρ (x - y) (-(basisVec i)) = _
  rw [map_neg]
  rfl

lemma pd_neg_of_even {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (he : ∀ x, ρ (-x) = ρ x) (i : Fin 2)
    (z : Plane) : pd i ρ (-z) = -pd i ρ z := by
  have h1 := pd_comp_sub hρ i 0 z
  have h2 : (fun w : Plane => ρ (0 - w)) = ρ := by
    funext w
    rw [zero_sub, he]
  rw [h2, zero_sub] at h1
  linarith

lemma fderiv_eq_pd (f : Plane → ℝ) (x v : Plane) :
    fderiv ℝ f x v = v 0 * pd 0 f x + v 1 * pd 1 f x := by
  conv_lhs => rw [eq_sum_basisVec v]
  rw [map_add, map_smul, map_smul]
  rfl

lemma contDiff_coord {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ) (i : Fin 2) :
    ContDiff ℝ ∞ fun y => Φ y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hΦ

lemma hasCompactSupport_coord {Φ : Plane → Plane} (hΦ : HasCompactSupport Φ) (i : Fin 2) :
    HasCompactSupport fun y => Φ y i :=
  hΦ.comp_left (g := fun v : Plane => v i) rfl

lemma divergence_eq_pd {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ) (x : Plane) :
    divergence Φ x = pd 0 (fun y => Φ y 0) x + pd 1 (fun y => Φ y 1) x := by
  have hd := hΦ.differentiable (by simp) x
  unfold divergence
  rw [fderiv_apply_coord hd, fderiv_apply_coord hd]
  rfl

lemma inner_fderiv_eq_pd {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ) (x v : Plane) :
    ⟪v, fderiv ℝ Φ x v⟫_ℝ = ∑ i, ∑ k, v k * v i * pd k (fun y => Φ y i) x := by
  have hd := hΦ.differentiable (by simp) x
  rw [inner_eq, fderiv_apply_coord hd, fderiv_apply_coord hd, fderiv_eq_pd, fderiv_eq_pd]
  simp only [Fin.sum_univ_two]
  ring

/-! ### Bounded measurable functions -/

lemma locallyIntegrable_of_bdd {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {B : ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ᵐ x, ‖f x‖ ≤ B) : LocallyIntegrable f volume :=
  (memLp_top_of_bound hf B hb).locallyIntegrable le_top

lemma aestronglyMeasurable_coord {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → Plane}
    (ha : AEStronglyMeasurable a μ) (i : Fin 2) : AEStronglyMeasurable (fun x => a x i) μ :=
  (show Continuous (fun y : Plane => y i) by fun_prop).comp_aestronglyMeasurable ha

lemma locallyIntegrable_coord {d : Plane → Plane} (hd : LocallyIntegrable d volume) (i : Fin 2) :
    LocallyIntegrable (fun x => d x i) volume := fun x => by
  obtain ⟨U, hU, hi⟩ := hd x
  exact ⟨U, hU, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).integrable_comp hi⟩

lemma abs_mul_coord_le {v : Plane} {M : ℝ} (hv : ‖v‖ ≤ M) (k i : Fin 2) :
    |v k * v i| ≤ M * M := by
  rw [abs_mul]
  exact mul_le_mul ((norm_apply_le v k).trans hv) ((norm_apply_le v i).trans hv) (abs_nonneg _)
    ((norm_nonneg _).trans hv)

lemma locallyIntegrable_quad {a : Plane → Plane} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ᵐ x, ‖a x‖ ≤ M) (k i : Fin 2) : LocallyIntegrable (fun x => a x k * a x i) volume :=
  locallyIntegrable_of_bdd (B := M * M)
    ((aestronglyMeasurable_coord ha k).mul (aestronglyMeasurable_coord ha i))
    (hb.mono fun _ hx => abs_mul_coord_le hx k i)

lemma integrable_mul_test {f φ : Plane → ℝ} (hf : LocallyIntegrable f volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : Integrable (fun x => f x * φ x) volume := by
  refine (hf.integrable_smul_left_of_hasCompactSupport hφ hc).congr (ae_of_all _ fun x => ?_)
  change φ x * f x = f x * φ x
  ring

/-! ### The convolution -/

lemma uconv_eq_right (K f : Plane → ℝ) :
    uconv K f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K := by
  funext x
  rw [convolution_def]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

lemma uconv_eq_left (K f : Plane → ℝ) :
    uconv K f = K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  rfl

lemma contDiff_uconv {K f : Plane → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (uconv K f) := by
  rw [uconv_eq_right]
  exact hKc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hK

lemma pd_uconv_left {K f : Plane → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (i : Fin 2) (x : Plane) :
    pd i (uconv K f) x = uconv (pd i K) f x := by
  rw [uconv_eq_right, uconv_eq_right]
  have h1 := (hKc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hK.of_le (by simp)) x).fderiv
  unfold pd
  rw [h1]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hKc.fderiv ℝ)
    (hK.continuous_fderiv (by simp)) x (basisVec i)

lemma pd_uconv_right {ρ h : Plane → ℝ} (hρ : Continuous ρ) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (i : Fin 2) (x : Plane) :
    pd i (uconv ρ h) x = uconv ρ (pd i h) x := by
  rw [uconv_eq_left, uconv_eq_left]
  have h1 := (hhc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hρ.locallyIntegrable (μ := (volume : Measure Plane))) (hh.of_le (by simp)) x).fderiv
  unfold pd
  rw [h1]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    (hρ.locallyIntegrable (μ := (volume : Measure Plane))) (hhc.fderiv ℝ)
    (hh.continuous_fderiv (by simp)) x (basisVec i)

lemma integrable_uconv {K f : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (x : Plane) :
    Integrable (fun y => K (x - y) * f y) volume := by
  have h1 : HasCompactSupport fun y => K (x - y) := hKc.comp_homeomorph (Homeomorph.subLeft x)
  exact hf.integrable_smul_left_of_hasCompactSupport (hK.comp (by fun_prop)) h1

lemma uconv_add {K f h : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume) (x : Plane) :
    uconv K (fun y => f y + h y) x = uconv K f x + uconv K h x := by
  unfold uconv
  rw [← integral_add (integrable_uconv hK hKc hf x) (integrable_uconv hK hKc hh x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change K (x - y) * (f y + h y) = K (x - y) * f y + K (x - y) * h y
  ring

lemma uconv_sub {K f h : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume) (x : Plane) :
    uconv K (fun y => f y - h y) x = uconv K f x - uconv K h x := by
  unfold uconv
  rw [← integral_sub (integrable_uconv hK hKc hf x) (integrable_uconv hK hKc hh x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change K (x - y) * (f y - h y) = K (x - y) * f y - K (x - y) * h y
  ring

lemma uconv_neg_left (K f : Plane → ℝ) (x : Plane) :
    uconv (fun z => -K z) f x = -uconv K f x := by
  unfold uconv
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change -K (x - y) * f y = -(K (x - y) * f y)
  ring

lemma uconv_congr_ae (K : Plane → ℝ) {f h : Plane → ℝ} (hfh : f =ᵐ[volume] h) (x : Plane) :
    uconv K f x = uconv K h x := by
  unfold uconv
  refine integral_congr_ae (hfh.mono fun y hy => ?_)
  change K (x - y) * f y = K (x - y) * h y
  rw [hy]

lemma uconv_eq_zero {K f : Plane → ℝ} {z : Plane} {r s : ℝ} (hK : ∀ x, s < ‖x‖ → K x = 0)
    (hf : ∀ x, r < ‖x - z‖ → f x = 0) {x : Plane} (hx : r + s < ‖x - z‖) : uconv K f x = 0 := by
  unfold uconv
  rw [← integral_zero Plane ℝ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change K (x - y) * f y = 0
  by_cases h : s < ‖x - y‖
  · rw [hK _ h, zero_mul]
  · have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      have := norm_add_le (x - y) (y - z)
      rwa [sub_add_sub_cancel] at this
    rw [hf y (by linarith [not_lt.1 h]), mul_zero]

/-- The integrand of the double integral of a convolution with a test function. -/
lemma integrable_prod_uconv {K f h : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (hh : Continuous h) (hhc : HasCompactSupport h) :
    Integrable (Function.uncurry fun x y => K (x - y) * (h x * f y))
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let S : Set Plane := (fun w : Plane × Plane => w.1 - w.2) '' (tsupport h ×ˢ tsupport K)
  have hS : IsCompact S :=
    (IsCompact.prod hhc hKc).image (by fun_prop)
  have hSK : ∀ x y, h x ≠ 0 → y ∉ S → K (x - y) = 0 := by
    intro x y hx hy
    by_contra hne
    refine hy ⟨(x, x - y), ⟨subset_tsupport _ hx, subset_tsupport _ hne⟩, ?_⟩
    change x - (x - y) = y
    abel
  have hfS : Integrable (S.indicator f) volume :=
    (hf.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuous hK
  have hhi : Integrable h (volume : Measure Plane) := hh.integrable_of_hasCompactSupport hhc
  have h1 := (hhi.mul_prod hfS).bdd_mul (c := C)
    (f := fun w : Plane × Plane => K (w.1 - w.2))
    (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun w => hC _)
  refine h1.congr (ae_of_all _ fun w => ?_)
  change K (w.1 - w.2) * (h w.1 * S.indicator f w.2) = K (w.1 - w.2) * (h w.1 * f w.2)
  by_cases hw : w.2 ∈ S
  · rw [Set.indicator_of_mem hw]
  · by_cases h0 : h w.1 = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [hSK _ _ h0 hw, zero_mul, zero_mul]

/-- The convolution moves to the other factor, with the reflected kernel. -/
lemma uconv_symm {K f h : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (hh : Continuous h) (hhc : HasCompactSupport h) :
    ∫ x, uconv K f x * h x = ∫ y, f y * uconv (fun z => K (-z)) h y := by
  have hi := integrable_prod_uconv hK hKc hf hh hhc
  have h1 : ∀ x, uconv K f x * h x = ∫ y, K (x - y) * (h x * f y) := by
    intro x
    unfold uconv
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change K (x - y) * f y * h x = K (x - y) * (h x * f y)
    ring
  simp_rw [h1]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ∫ x, K (x - y) * (h x * f y) = f y * ∫ x, K (-(y - x)) * h x
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change K (x - y) * (h x * f y) = f y * (K (-(y - x)) * h x)
  rw [neg_sub]
  ring

lemma uconv_symm_of_even {K f h : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (he : ∀ x, K (-x) = K x) (hf : LocallyIntegrable f volume) (hh : Continuous h)
    (hhc : HasCompactSupport h) : ∫ x, uconv K f x * h x = ∫ y, f y * uconv K h y := by
  rw [uconv_symm hK hKc hf hh hhc]
  have h1 : (fun z => K (-z)) = K := funext he
  rw [h1]

/-- The convolution with the derivative of an even mollifier, tested with `h`. -/
lemma uconv_pd_symm {ρ f h : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (he : ∀ x, ρ (-x) = ρ x) (hf : LocallyIntegrable f volume) (hh : Continuous h)
    (hhc : HasCompactSupport h) (k : Fin 2) :
    ∫ x, uconv (pd k ρ) f x * h x = -∫ y, f y * pd k (uconv ρ h) y := by
  rw [uconv_symm (contDiff_pd hρ k).continuous (hasCompactSupport_pd hρc k) hf hh hhc,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change f y * uconv (fun z => pd k ρ (-z)) h y = -(f y * pd k (uconv ρ h) y)
  have h1 : (fun z => pd k ρ (-z)) = fun z => -pd k ρ z := funext fun z => pd_neg_of_even hρ he k z
  rw [h1, uconv_neg_left, pd_uconv_left hρ hρc hh.locallyIntegrable]
  ring

lemma hasCompactSupport_uconv {K h : Plane → ℝ} (hKc : HasCompactSupport K)
    (hhc : HasCompactSupport h) : HasCompactSupport (uconv K h) := by
  rw [uconv_eq_left]
  exact hKc.convolution (ContinuousLinearMap.mul ℝ ℝ) hhc

/-! ### The mollification in coordinates -/

lemma mollify_apply {ρ : Plane → ℝ} {d : Plane → Plane} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hd : LocallyIntegrable d volume) (x : Plane) (i : Fin 2) :
    mollify ρ d x i = uconv ρ (fun y => d y i) x := by
  have h1 : HasCompactSupport fun y => ρ (x - y) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hi : Integrable (fun y => ρ (x - y) • d y) volume :=
    hd.integrable_smul_left_of_hasCompactSupport (hρ.comp (by fun_prop)) h1
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).integral_comp_comm hi).symm

lemma contDiff_mollify {ρ : Plane → ℝ} {d : Plane → Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hd : LocallyIntegrable d volume) :
    ContDiff ℝ ∞ (mollify ρ d) := by
  rw [contDiff_euclidean]
  intro i
  have h1 : (fun x => mollify ρ d x i) = uconv ρ (fun y => d y i) :=
    funext fun x => mollify_apply hρ.continuous hρc hd x i
  rw [h1]
  exact contDiff_uconv hρ hρc (locallyIntegrable_coord hd i)

lemma localTest_apply {ρ θ : Plane → ℝ} {d : Plane → Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hθ : ContDiff ℝ ∞ θ) (hd : LocallyIntegrable d volume)
    (x : Plane) (i : Fin 2) :
    localTest ρ θ d x i = uconv ρ (fun y => θ y * uconv ρ (fun w => d w i) y) x := by
  have h1 : Continuous fun y => θ y • mollify ρ d y :=
    (hθ.smul (contDiff_mollify hρ hρc hd)).continuous
  unfold localTest
  rw [mollify_apply hρ.continuous hρc h1.locallyIntegrable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ρ (x - y) * (θ y * mollify ρ d y i) = ρ (x - y) * (θ y * uconv ρ (fun w => d w i) y)
  rw [mollify_apply hρ.continuous hρc hd]

lemma contDiff_localTest {ρ θ : Plane → ℝ} {d : Plane → Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hθ : ContDiff ℝ ∞ θ) (hd : LocallyIntegrable d volume) :
    ContDiff ℝ ∞ (localTest ρ θ d) :=
  contDiff_mollify hρ hρc
    (hθ.smul (contDiff_mollify hρ hρc hd)).continuous.locallyIntegrable

lemma hasCompactSupport_localTest {ρ θ : Plane → ℝ} {d : Plane → Plane} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hd : LocallyIntegrable d volume) : HasCompactSupport (localTest ρ θ d) := by
  have h1 : ∀ i : Fin 2, HasCompactSupport fun x => localTest ρ θ d x i := by
    intro i
    rw [show (fun x => localTest ρ θ d x i)
      = uconv ρ (fun y => θ y * uconv ρ (fun w => d w i) y) from
        funext fun x => localTest_apply hρ hρc hθ hd x i]
    exact hasCompactSupport_uconv hρc hθc.mul_right
  refine HasCompactSupport.intro (IsCompact.union (h1 0) (h1 1)) fun x hx => ?_
  rw [Set.mem_union, not_or] at hx
  ext i
  fin_cases i
  · exact image_eq_zero_of_notMem_tsupport (f := fun y => localTest ρ θ d y 0) hx.1
  · exact image_eq_zero_of_notMem_tsupport (f := fun y => localTest ρ θ d y 1) hx.2

/-! ### The pairing in coordinates -/

lemma integral_inner_fderiv {a : Plane → Plane} {M : ℝ} (ha : AEStronglyMeasurable a volume)
    (hb : ∀ᵐ x, ‖a x‖ ≤ M) {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (fun x => ⟪a x, fderiv ℝ Φ x (a x)⟫_ℝ) volume ∧
      ∫ x, ⟪a x, fderiv ℝ Φ x (a x)⟫_ℝ
        = ∑ i, ∑ k, ∫ x, a x k * a x i * pd k (fun y => Φ y i) x := by
  have hi : ∀ i k : Fin 2, Integrable (fun x => a x k * a x i * pd k (fun y => Φ y i) x) volume :=
    fun i k => integrable_mul_test (locallyIntegrable_quad ha hb k i)
      (contDiff_pd (contDiff_coord hΦ i) k).continuous
      (hasCompactSupport_pd (hasCompactSupport_coord hc i) k)
  have h1 : (fun x => ⟪a x, fderiv ℝ Φ x (a x)⟫_ℝ)
      = fun x => ∑ i, ∑ k, a x k * a x i * pd k (fun y => Φ y i) x :=
    funext fun x => inner_fderiv_eq_pd hΦ x (a x)
  rw [h1]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hi i k

lemma integral_mul_divergence {p : Plane → ℝ} (hp : LocallyIntegrable p volume)
    {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∫ x, p x * divergence Φ x = ∑ i, ∫ x, p x * pd i (fun y => Φ y i) x := by
  have hi : ∀ i : Fin 2, Integrable (fun x => p x * pd i (fun y => Φ y i) x) volume :=
    fun i => integrable_mul_test hp (contDiff_pd (contDiff_coord hΦ i) i).continuous
      (hasCompactSupport_pd (hasCompactSupport_coord hc i) i)
  rw [Fin.sum_univ_two, ← integral_add (hi 0) (hi 1)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change p x * divergence Φ x
    = p x * pd 0 (fun y => Φ y 0) x + p x * pd 1 (fun y => Φ y 1) x
  rw [divergence_eq_pd hΦ]
  ring

lemma momentumPairing_eq {a b : Plane → Plane} {p q : Plane → ℝ} {M : ℝ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (haM : ∀ᵐ x, ‖a x‖ ≤ M) (hbM : ∀ᵐ x, ‖b x‖ ≤ M) (hp : LocallyIntegrable p volume)
    (hq : LocallyIntegrable q volume) {Φ : Plane → Plane} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) :
    momentumPairing a b p q Φ
      = ∑ i, (flux a p (fun y => Φ y i) i - flux b q (fun y => Φ y i) i) := by
  obtain ⟨ia, ea⟩ := integral_inner_fderiv ha haM hΦ hc
  obtain ⟨ib, eb⟩ := integral_inner_fderiv hb hbM hΦ hc
  unfold momentumPairing flux
  rw [integral_sub ia ib, ea, eb, integral_mul_divergence hp hΦ hc,
    integral_mul_divergence hq hΦ hc]
  simp only [Fin.sum_univ_two]
  ring

end NestedVortices
