-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.ZeroShell
public import NestedVortices.Series
public import NestedVortices.SmoothToWeak

/-!
# Regularity of the limit field away from one curve
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Norms of one level -/

lemma lam_eq_pow (m : ℕ) : lam m = (1 / 9 : ℝ) ^ m := by unfold lam; rw [one_div, inv_pow]

lemma amp_le_one {m : ℕ} (hm : 1 ≤ m) : amp m ≤ 1 := by
  unfold amp
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.one_le_sqrt]; exact_mod_cast hm

lemma zeroVortex_outside (g : Cutoff) (m : ℕ) {c x : Plane} (hx : 2 * lam m < ‖x - c‖) :
    zeroVortex g m (x - c) = 0 := scaledVortex_of_ge g _ (lam_pos m) hx.le

lemma norm_zeroVortex_le (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) (y : Plane) :
    ‖zeroVortex g m y‖ ≤ 2 := by
  have h := norm_scaledVortex_le_two g (speed_nonneg m) (lam_pos m) y
  rw [speed, div_mul_cancel₀ _ (lam_pos m).ne'] at h
  exact h.trans (by linarith [amp_le_one hm])

/-- The curl of one level. -/
def levelCurl (g : Cutoff) (m : ℕ) : Plane → ℝ := vorticity (zeroVortex g m)

lemma exists_levelCurl_le (g : Cutoff) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m, 1 ≤ m → ∀ y,
    |levelCurl g m y| ≤ C * 9 ^ m := by
  obtain ⟨C, hC0, hC⟩ := exists_iteratedFDeriv_unit_le g 1
  refine ⟨2 * C, by positivity, fun m hm y => ?_⟩
  have h1 := norm_iteratedFDeriv_scaledVortex_le hC (speed_nonneg m) (lam_pos m) y
  rw [norm_iteratedFDeriv_one, pow_one] at h1
  have h2 : speed m * lam m * ((lam m)⁻¹ * C) = speed m * C := by
    have := (lam_pos m).ne'; field_simp
  rw [h2] at h1
  have h3 : speed m ≤ 9 ^ m := by
    rw [speed, lam, div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (amp_le_one hm)
  refine (abs_vorticity_le _ _).trans ?_
  unfold zeroVortex
  nlinarith [mul_le_mul_of_nonneg_right h3 hC0]

lemma levelCurl_eq_zero (g : Cutoff) (m : ℕ) {y : Plane} (hy : 2 * lam m < ‖y‖) :
    levelCurl g m y = 0 := by
  have h : fderiv ℝ (zeroVortex g m) y = 0 :=
    fderiv_eq_zero_of_le_norm (contDiff_zeroVortex g m)
      (fun w hw => scaledVortex_of_ge g _ (lam_pos m) hw.le) hy.le
  unfold levelCurl vorticity; rw [h]; simp

lemma continuous_levelCurl (g : Cutoff) (m : ℕ) : Continuous (levelCurl g m) :=
  (contDiff_vorticity (contDiff_zeroVortex g m)).continuous

/-- The vorticity of the limit field away from `Y_∞(t)`. -/
def limitCurl (g : Cutoff) (t : ℝ) (x : Plane) : ℝ :=
  ∑' m : ℕ, levelCurl g (m + 1) (x - zeroCentre (m + 1) t)

lemma levelCurl_vanish (g : Cutoff) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} {x : Plane}
    (hx : 25 / 8 * lam m < ‖x - limitCentre t‖) : levelCurl g m (x - zeroCentre m t) = 0 := by
  refine levelCurl_eq_zero g m ?_
  have h1 := norm_limitCentre_sub_le hm t
  have h2 : ‖x - limitCentre t‖ ≤ ‖x - zeroCentre m t‖ + ‖limitCentre t - zeroCentre m t‖ := by
    rw [show x - limitCentre t = (x - zeroCentre m t) - (limitCentre t - zeroCentre m t) by abel]
    exact norm_sub_le _ _
  linarith

lemma exists_level_small {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n, N < n → 25 / 8 * lam n < η := by
  have h1 : Tendsto (fun n => 25 / 8 * lam n) atTop (𝓝 0) := by
    have : lam = fun m : ℕ => (1 / 9 : ℝ) ^ m := funext lam_eq_pow
    rw [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (25 / 8)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const hη)
  exact ⟨N, fun n hn => hN n hn.le⟩

lemma tendsto_limitCurl (g : Cutoff) {t : ℝ} {x : Plane} (hx : x ≠ limitCentre t) :
    Tendsto (fun n => ∑ m ∈ Finset.range n, levelCurl g (m + 1) (x - zeroCentre (m + 1) t)) atTop
      (𝓝 (limitCurl g t x)) := by
  obtain ⟨N, hN⟩ := exists_level_small (norm_pos_iff.2 (sub_ne_zero.2 hx))
  have hz : ∀ m, m ∉ Finset.range N → levelCurl g (m + 1) (x - zeroCentre (m + 1) t) = 0 :=
    fun m hm => levelCurl_vanish g (by omega) (hN _ (by simp at hm; omega))
  exact (summable_of_ne_finset_zero hz).hasSum.tendsto_sum_nat

lemma aestronglyMeasurable_limitCurl (g : Cutoff) (t : ℝ) :
    AEStronglyMeasurable (limitCurl g t) volume := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) ?_ (f := fun (n : ℕ) x =>
    ∑ m ∈ Finset.range n, levelCurl g (m + 1) (x - zeroCentre (m + 1) t))
  · exact (continuous_finsetSum _ fun m _ =>
      (continuous_levelCurl g _).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_ne_limitCentre t] with x hx using tendsto_limitCurl g hx

/-- The limit field is smooth away from the curve `Y_∞`. -/
theorem limitField_smooth (g : Cutoff) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Plane => limitField g z.1 z.2) {z | z.2 ≠ limitCentre z.1} := by
  rintro ⟨t, x⟩ hx
  have h0 : 0 < ‖x - limitCentre t‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  obtain ⟨N, hN⟩ := exists_level_small (half_pos h0)
  have hc : Continuous fun z : ℝ × Plane => ‖z.2 - limitCentre z.1‖ :=
    (continuous_snd.sub (continuous_limitCentre.comp continuous_fst)).norm
  have hev : (fun z : ℝ × Plane => limitField g z.1 z.2)
      =ᶠ[𝓝 (t, x)] fun z => approxField g N z.1 z.2 := by
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (half_lt_self h0)] with z hz
    exact limitField_of_vanish g fun n hn => zeroVortex_eq_zero g (by omega) ((hN n hn).trans hz)
  exact ((contDiff_approxField_joint g N).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ### The series in `L^q` -/

/-- The bound `C 9^m (4 λ_m²)^{1/q}` of the norm of the curl of level `m`. -/
lemma exists_curl_series (g : Cutoff) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ Summable a ∧ ∀ m t,
      eLpNorm (fun x => levelCurl g (m + 1) (x - zeroCentre (m + 1) t)) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal (a m) := by
  obtain ⟨C, hC0, hC⟩ := exists_levelCurl_le g
  have hq0 : 0 < q := by linarith
  set ρ : ℝ := 9 * (1 / 81 : ℝ) ^ q⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h1 : (1 / 2 : ℝ) < q⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hq0 hq2
    have h2 : (1 / 81 : ℝ) ^ q⁻¹ < (1 / 81 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) h1
    have h3 : (1 / 81 : ℝ) ^ (1 / 2 : ℝ) = 1 / 9 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 81 : ℝ) = (1 / 9) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hρ]; linarith
  set K : ℝ := C * (4 * unitArea) ^ q⁻¹ with hK
  have hU := unitArea_nonneg
  refine ⟨fun m => K * ρ ^ (m + 1), fun m => by positivity, ?_, fun m t => ?_⟩
  · refine Summable.mul_left K ?_
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hρ0 hρ1)
  · refine (eLpNorm_le_of_disc (c := zeroCentre (m + 1) t) (r := 2 * lam (m + 1))
      (M := C * 9 ^ (m + 1)) ((continuous_levelCurl g _).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
      (by linarith [lam_pos (m + 1)]) (by positivity) hq1
      (fun x => by rw [Real.norm_eq_abs]; exact hC _ (by omega) _)
      (fun x hx => levelCurl_eq_zero g _ hx)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have h1 : (2 * lam (m + 1)) ^ 2 * unitArea = (4 * unitArea) * (1 / 81) ^ (m + 1) := by
      rw [lam_eq_pow, show (1 / 81 : ℝ) = (1 / 9) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1),
        pow_mul]; ring
    have h2 : ((1 / 81 : ℝ) ^ (m + 1)) ^ q⁻¹ = ((1 / 81 : ℝ) ^ q⁻¹) ^ (m + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [h1, Real.mul_rpow (by positivity) (by positivity), h2, hK, hρ]
    simp only [mul_pow]; ring

/-- The levels are summable in `L^q` for every finite `q ≥ 1`. -/
lemma exists_level_series (g : Cutoff) {q : ℝ} (hq1 : 1 ≤ q) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ Summable a ∧ ∀ m t,
      eLpNorm (fun x => zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal (a m) := by
  have hq0 : 0 < q := by linarith
  set ρ : ℝ := (1 / 81 : ℝ) ^ q⁻¹ with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hU := unitArea_nonneg
  set K : ℝ := 2 * (4 * unitArea) ^ q⁻¹ with hK
  refine ⟨fun m => K * ρ ^ (m + 1), fun m => by positivity, ?_, fun m t => ?_⟩
  · exact ((summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (by positivity) hρ1)).mul_left K
  · refine (eLpNorm_le_of_disc (c := zeroCentre (m + 1) t) (r := 2 * lam (m + 1)) (M := 2)
      ((contDiff_zeroVortex g _).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
      (by linarith [lam_pos (m + 1)]) (by positivity) hq1
      (fun x => norm_zeroVortex_le g (by omega) _)
      (fun x hx => zeroVortex_outside g _ hx)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have h1 : (2 * lam (m + 1)) ^ 2 * unitArea = (4 * unitArea) * (1 / 81) ^ (m + 1) := by
      rw [lam_eq_pow, show (1 / 81 : ℝ) = (1 / 9) ^ 2 by norm_num, ← pow_mul, mul_comm 2 (m + 1),
        pow_mul]; ring
    have h2 : ((1 / 81 : ℝ) ^ (m + 1)) ^ q⁻¹ = ((1 / 81 : ℝ) ^ q⁻¹) ^ (m + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [h1, Real.mul_rpow (by positivity) (by positivity), h2, hK, hρ]; ring

lemma approxField_eq_range (g : Cutoff) (J : ℕ) (t : ℝ) (x : Plane) : approxField g J t x
    = ∑ m ∈ Finset.range J, zeroVortex g (m + 1) (x - zeroCentre (m + 1) t) := by
  unfold approxField
  rw [Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun n => zeroVortex g n (x - zeroCentre n t)) 0 J 1]
  rfl

/-- The approximations converge in `L^q`, uniformly in time. -/
lemma exists_approx_rate (g : Cutoff) {q : ℝ} (hq1 : 1 ≤ q) :
    ∃ τ : ℕ → ℝ, (∀ J, 0 ≤ τ J) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ J t, eLpNorm (fun x => approxField g J t x - limitField g t x) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal (τ J)) ∧
      ∀ t, eLpNorm (limitField g t) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (τ 0) := by
  obtain ⟨a, ha0, ha, hfa⟩ := exists_level_series g hq1
  have hp : 1 ≤ ENNReal.ofReal q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hm : ∀ t (m : ℕ), AEStronglyMeasurable
      (fun x => zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)) volume := fun t m =>
    ((contDiff_zeroVortex g _).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hlim : ∀ t, ∀ᵐ x, Tendsto (fun n => ∑ m ∈ Finset.range n,
      zeroVortex g (m + 1) (x - zeroCentre (m + 1) t)) atTop (𝓝 (limitField g t x)) := fun t => by
    filter_upwards [ae_ne_limitCentre t] with x hx
    simp_rw [← approxField_eq_range]; exact tendsto_approxField_apply g hx
  refine ⟨fun J => ∑' m, a (m + J), fun J => tsum_nonneg fun m => ha0 _, tendsto_sum_nat_add a,
    fun J t => ?_, fun t => ?_⟩
  · simp_rw [approxField_eq_range]
    exact eLpNorm_partial_sub_le hp (hm t) ha0 ha (fun m => hfa m t)
      (aestronglyMeasurable_limitField g t) (hlim t) J
  · simpa using eLpNorm_sum_limit_le hp (hm t) ha0 ha (fun m => hfa m t)
      (aestronglyMeasurable_limitField g t) (hlim t)

lemma integrable_inner_of_bound {f w : Plane → Plane} (hf : Integrable f volume)
    (hw : Continuous w) {K : ℝ} (hK : ∀ x, ‖w x‖ ≤ K) :
    Integrable (fun x => ⟪f x, w x⟫_ℝ) volume := by
  refine (hf.norm.mul_const K).mono' (hf.1.inner hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))

/-- Convergence in `L¹` against a bounded function. -/
lemma tendsto_integral_of_eLpNorm_one {F : Type*} [NormedAddCommGroup F] {f : ℕ → Plane → F}
    {f₀ : Plane → F} {B : F → Plane → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hB : ∀ n, ∀ x, ‖B (f n x) x - B (f₀ x) x‖ ≤ K * ‖f n x - f₀ x‖)
    (hi : ∀ n, Integrable (fun x => B (f n x) x) volume)
    (hi₀ : Integrable (fun x => B (f₀ x) x) volume)
    (hf : ∀ n, AEStronglyMeasurable (fun x => f n x - f₀ x) volume)
    (h : Tendsto (fun n => eLpNorm (fun x => f n x - f₀ x) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, B (f n x) x) atTop (𝓝 (∫ x, B (f₀ x) x)) := by
  refine tendsto_integral_of_L1 _ hi₀.1 (Eventually.of_forall hi) ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal K * eLpNorm (fun x => f n x - f₀ x) 1 volume) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun n => ?_
  simp only
  rw [eLpNorm_one_eq_lintegral_enorm (hf n), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul _hK]
  exact ENNReal.ofReal_le_ofReal (hB n x)

/-- The vorticity in the sense of distributions is a function, and it is bounded in `L^q`
uniformly in time for every `1 ≤ q < 2`. -/
theorem limitField_vorticity (g : Cutoff) :
    ∃ w : ℝ → Plane → ℝ, (∀ t, HasWeakVorticity (limitField g t) (w t)) ∧
      ∀ q : ℝ, 1 ≤ q → q < 2 → ∃ C : ℝ, ∀ t,
        eLpNorm (w t) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
  have hm : ∀ t (m : ℕ), AEStronglyMeasurable
      (fun x => levelCurl g (m + 1) (x - zeroCentre (m + 1) t)) volume := fun t m =>
    ((continuous_levelCurl g _).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hlim : ∀ t, ∀ᵐ x, Tendsto (fun n => ∑ m ∈ Finset.range n,
      levelCurl g (m + 1) (x - zeroCentre (m + 1) t)) atTop (𝓝 (limitCurl g t x)) := fun t => by
    filter_upwards [ae_ne_limitCentre t] with x hx using tendsto_limitCurl g hx
  have hbound : ∀ q : ℝ, 1 ≤ q → q < 2 → ∃ C : ℝ, ∀ t,
      eLpNorm (limitCurl g t) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
    intro q hq1 hq2
    obtain ⟨a, ha0, ha, hfa⟩ := exists_curl_series g hq1 hq2
    have hp : 1 ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
    exact ⟨∑' m, a m, fun t => eLpNorm_sum_limit_le hp (hm t) ha0 ha (fun m => hfa m t)
      (aestronglyMeasurable_limitCurl g t) (hlim t)⟩
  refine ⟨limitCurl g, fun t => ?_, hbound⟩
  -- integrability at `q = 1`
  obtain ⟨C, hC⟩ := hbound 1 le_rfl one_lt_two
  have hwi : Integrable (limitCurl g t) volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    have := hC t
    rw [ENNReal.ofReal_one] at this
    exact this.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hwi.locallyIntegrable, fun φ hφ hc => ?_⟩
  -- bounds of the test function
  obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨K₂, hK₂⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ 0)
  have hψc : Continuous fun x => perp (gradient φ x) :=
    perpL.continuous.comp (contDiff_gradient hφ).continuous
  have hψb : ∀ x, ‖perp (gradient φ x)‖ ≤ K₂ := fun x => by
    rw [norm_perp, norm_gradient]; exact hK₂ x
  obtain ⟨τ, hτ0, hτ, hτ1, hτ2⟩ := exists_approx_rate g (le_refl (1 : ℝ))
  obtain ⟨a, ha0, ha, hfa⟩ := exists_curl_series g (le_refl (1 : ℝ)) one_lt_two
  rw [ENNReal.ofReal_one] at hτ1 hτ2 hfa
  have hui : Integrable (limitField g t) volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    exact (hτ2 t).trans_lt ENNReal.ofReal_lt_top
  have hsupp : ∀ J, HasCompactSupport (approxField g J t) := by
    intro J
    refine HasCompactSupport.intro (K := ⋃ m ∈ Finset.Icc 1 J,
      Metric.closedBall (zeroCentre m t) (2 * lam m))
      ((Finset.Icc 1 J).isCompact_biUnion fun m _ => isCompact_closedBall _ _) fun x hx => ?_
    simp only [mem_iUnion, not_exists] at hx
    unfold approxField
    refine Finset.sum_eq_zero fun m hm => zeroVortex_outside g m ?_
    have := hx m hm
    rwa [mem_closedBall_iff_norm, not_le] at this
  have hvi : ∀ J, Integrable (approxField g J t) volume := fun J =>
    (contDiff_approxField g J t).continuous.integrable_of_hasCompactSupport (hsupp J)
  -- the vorticity of the approximations
  have hcurl : ∀ J x, vorticity (approxField g J t) x
      = ∑ m ∈ Finset.range J, levelCurl g (m + 1) (x - zeroCentre (m + 1) t) := by
    intro J x
    have hd : HasFDerivAt (approxField g J t) (∑ m ∈ Finset.range J,
        fderiv ℝ (zeroVortex g (m + 1)) (x - zeroCentre (m + 1) t)) x := by
      rw [show approxField g J t = fun x => ∑ m ∈ Finset.range J,
        zeroVortex g (m + 1) (x - zeroCentre (m + 1) t) from
          funext fun x => approxField_eq_range g J t x]
      refine HasFDerivAt.fun_sum fun m _ => ?_
      have h1 := (((contDiff_zeroVortex g (m + 1)).differentiable (by simp))
        (x - zeroCentre (m + 1) t)).hasFDerivAt
      have h2 := h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (zeroCentre (m + 1) t))
      simpa [Function.comp_def] using h2
    have hap : ∀ (v : Plane) (i : Fin 2), (∑ m ∈ Finset.range J,
        fderiv ℝ (zeroVortex g (m + 1)) (x - zeroCentre (m + 1) t)) v i
        = ∑ m ∈ Finset.range J, fderiv ℝ (zeroVortex g (m + 1)) (x - zeroCentre (m + 1) t) v i :=
      fun v i => map_sum ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp
        (ContinuousLinearMap.apply ℝ Plane v)) _ _
    unfold vorticity levelCurl vorticity
    rw [hd.fderiv, Finset.sum_sub_distrib, hap, hap]
  have hci : ∀ J, Integrable (vorticity (approxField g J t)) volume := by
    intro J
    refine (contDiff_vorticity
      (contDiff_approxField g J t)).continuous.integrable_of_hasCompactSupport
      ((hsupp J).fderiv (𝕜 := ℝ) |>.mono fun x hx => ?_)
    simp only [Function.mem_support] at hx ⊢
    intro h; apply hx; unfold vorticity; rw [h]; simp
  -- the limits
  have hL : Tendsto (fun J => ∫ x, ⟪approxField g J t x, perp (gradient φ x)⟫_ℝ) atTop
      (𝓝 (∫ x, ⟪limitField g t x, perp (gradient φ x)⟫_ℝ)) := by
    refine tendsto_integral_of_eLpNorm_one (f := fun J => approxField g J t)
      (B := fun v x => ⟪v, perp (gradient φ x)⟫_ℝ) hK₂0 (fun J x => ?_) (fun J => ?_) ?_
      (fun J => (hvi J).1.sub hui.1) ?_
    · rw [← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hψb x) (norm_nonneg _)
    · exact integrable_inner_of_bound (hvi J) hψc hψb
    · exact integrable_inner_of_bound hui hψc hψb
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.tendsto_ofReal hτ) (fun _ => bot_le) fun J => hτ1 J t
  have hR : Tendsto (fun J => ∫ x, vorticity (approxField g J t) x * φ x) atTop
      (𝓝 (∫ x, limitCurl g t x * φ x)) := by
    refine tendsto_integral_of_eLpNorm_one (f := fun J => vorticity (approxField g J t))
      (B := fun v x => v * φ x) hK₁0 (fun J x => ?_) (fun J => ?_) ?_
      (fun J => (hci J).1.sub hwi.1) ?_
    · rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK₁ x) (norm_nonneg _)
    · exact (hci J).mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hK₁)
    · exact hwi.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hK₁)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (g := fun _ => 0) (h := fun J => ENNReal.ofReal (∑' m, a (m + J)))
        (by simpa using ENNReal.tendsto_ofReal (tendsto_sum_nat_add a)) (fun _ => bot_le)
        fun J => ?_
      simp_rw [hcurl]
      exact eLpNorm_partial_sub_le le_rfl (hm t) ha0 ha (fun m => hfa m t)
        (aestronglyMeasurable_limitCurl g t) (hlim t) J
  refine tendsto_nhds_unique hL ?_
  have : ∀ J, ∫ x, ⟪approxField g J t x, perp (gradient φ x)⟫_ℝ
      = -∫ x, vorticity (approxField g J t) x * φ x := fun J =>
    (hasWeakVorticity_of_smooth (contDiff_approxField g J t)).2 φ hφ hc
  simp_rw [this]
  exact hR.neg

end NestedVortices
