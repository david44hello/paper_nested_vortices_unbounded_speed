-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Viscous

/-!
# Theorem 1.3 for positive viscosity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Mean energy on a disc -/

lemma viscousDiscs_area (x : Plane) {R : ℝ} (hR : 0 < R) :
    volume.real (Metric.closedBall x R) = Real.pi * R ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two] <;> try positivity
  simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal] <;> ring

/-- A uniform lower bound for the speed gives a lower bound for the mean energy. -/
lemma viscousDiscs_mean_ge {v : Plane → Plane} (hv : Continuous v) {x : Plane}
    {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hlower : ∀ y ∈ Metric.closedBall x R, L ≤ ‖v y‖) :
    L ^ 2 ≤ (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2 := by
  have hc : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  have hm : MeasurableSet (Metric.closedBall x R) :=
    Metric.isClosed_closedBall.measurableSet
  have hi₁ : IntegrableOn (fun _ : Plane => L ^ 2) (Metric.closedBall x R) volume :=
    integrableOn_const hc.measure_lt_top.ne
  have hi₂ : IntegrableOn (fun y => ‖v y‖ ^ 2) (Metric.closedBall x R) volume :=
    (hv.norm.pow 2).continuousOn.integrableOn_compact hc
  have hpoint : ∀ y ∈ Metric.closedBall x R, L ^ 2 ≤ ‖v y‖ ^ 2 := by
    intro y hy
    exact pow_le_pow_left₀ hL (hlower y hy) 2
  have hint : Real.pi * R ^ 2 * L ^ 2 ≤
      ∫ y in Metric.closedBall x R, ‖v y‖ ^ 2 := by
    have h := setIntegral_mono_on hi₁ hi₂ hm hpoint
    rw [setIntegral_const, smul_eq_mul, viscousDiscs_area x hR] at h
    exact h
  have hA : 0 < Real.pi * R ^ 2 := by positivity
  calc
    L ^ 2 = (Real.pi * R ^ 2)⁻¹ * (Real.pi * R ^ 2 * L ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (inv_pos.2 hA).le

lemma viscousDiscs_threshold {K : ℝ} (hK : 1 ≤ K) {d : ℕ}
    (hd : 13 / 4 + 4 * Real.sqrt K < d) :
    0 ≤ (1 / 4 : ℝ) * ((d : ℝ) - 13 / 4) ∧
      K < ((1 / 4 : ℝ) * ((d : ℝ) - 13 / 4)) ^ 2 := by
  have h : Real.sqrt K < (1 / 4 : ℝ) * ((d : ℝ) - 13 / 4) := by
    linarith only [hd]
  have hL : 0 ≤ (1 / 4 : ℝ) * ((d : ℝ) - 13 / 4) :=
    (Real.sqrt_nonneg K).trans h.le
  refine ⟨hL, ?_⟩
  calc
    K = (Real.sqrt K) ^ 2 := (Real.sq_sqrt (zero_le_one.trans hK)).symm
    _ < _ := (sq_lt_sq₀ (Real.sqrt_nonneg K) hL).2 h

/-! ### Properties of the rescaled initial field -/

/-- Smoothness, compact support and vanishing divergence under scaling. -/
lemma viscousDiscs_regular {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hdiv : ∀ x, divergence v x = 0)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ ∞ (fun y : Plane => a • v (b • y)) ∧
      HasCompactSupport (fun y : Plane => a • v (b • y)) ∧
      ∀ x, divergence (fun y : Plane => a • v (b • y)) x = 0 := by
  have hw : ContDiff ℝ ∞ (fun y : Plane => v (b • y)) :=
    hv.comp (contDiff_const_smul _)
  have hwc : HasCompactSupport (fun y : Plane => v (b • y)) :=
    hc.comp_smul hb.ne'
  have hac : HasCompactSupport (fun y : Plane => a • v (b • y)) :=
    hwc.comp_left (g := fun z : Plane => a • z) (smul_zero a)
  refine ⟨hw.const_smul a, hac, ?_⟩
  intro x
  have hd : HasFDerivAt (fun y : Plane => a • v (b • y))
      (a • fderiv ℝ (fun y : Plane => v (b • y)) x) x :=
    (hw.differentiable (by simp) x).hasFDerivAt.const_smul a
  have he : fderiv ℝ (fun y : Plane => v (b • y)) x =
      b • fderiv ℝ v (b • x) := fderiv_comp_smul b
  calc
    divergence (fun y : Plane => a • v (b • y)) x =
        a * (b * divergence v (b • x)) := by
      unfold divergence
      rw [hd.fderiv, he]
      change a * (b * fderiv ℝ v (b • x) (basisVec 0) 0)
        + a * (b * fderiv ℝ v (b • x) (basisVec 1) 1) = _
      ring
    _ = 0 := by rw [hdiv (b • x), mul_zero, mul_zero]

/-- For a fixed smooth compactly supported field and bounded positive spatial scales,
all orders of derivatives of the rescaled fields have uniform bounds. -/
lemma viscousDiscs_derivatives {v : Plane → Plane} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (A : ℝ) :
    ∃ B : ℕ → ℝ, ∀ b : ℝ, 0 < b → b ≤ A → ∀ (m : ℕ) (x : Plane),
      ‖iteratedFDeriv ℝ m (fun y : Plane => (1 / 4 : ℝ) • v (b • y)) x‖ ≤ B m := by
  classical
  have hbound : ∀ m : ℕ, ∃ C : ℝ, ∀ z : Plane, ‖iteratedFDeriv ℝ m v z‖ ≤ C := by
    intro m
    exact (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      (hv.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using hbound
  refine ⟨fun m => (1 / 4 : ℝ) * (A ^ m * C m), ?_⟩
  intro b hb hbA m x
  have hv' : ContDiff ℝ m v := hv.of_le (by exact_mod_cast le_top)
  have hw : ContDiff ℝ m (fun y : Plane => v (b • y)) :=
    hv'.comp (contDiff_const_smul _)
  have hA : 0 ≤ A := hb.le.trans hbA
  rw [iteratedFDeriv_const_smul_apply' hw.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hv']
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Real.norm_of_nonneg (pow_nonneg hb.le m)]
  have hpow : b ^ m ≤ A ^ m := pow_le_pow_left₀ hb.le hbA m
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hpow (hC m (b • x)) (norm_nonneg _) (pow_nonneg hA m))
    (by norm_num)

/-- The initial speed is bounded above by `27/8` before rescaling. -/
lemma viscousDiscs_initial_upper (g : Cutoff) (J : ℕ) (x : Plane) :
    ‖nestedFlow g J 0 x‖ ≤ 27 / 8 := by
  have h := norm_nestedFlow_le g J (t := 0) le_rfl x
  have hsum : ∑ i ∈ Finset.Icc 1 J, min 2 (angularSpeed J i * 0) = (0 : ℝ) := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsum, mul_zero, add_zero] at h
  exact h

lemma viscousDiscs_supNorm (g : Cutoff) {J : ℕ} (hJ : 1 ≤ J)
    {b : ℝ} (hb : 0 < b)
    (hc : Continuous (fun y : Plane => (1 / 4 : ℝ) • nestedFlow g J 0 (b • y))) :
    ENNReal.ofReal (3 / 8) ≤
      supNorm (fun y : Plane => (1 / 4 : ℝ) • nestedFlow g J 0 (b • y)) ∧
    supNorm (fun y : Plane => (1 / 4 : ℝ) • nestedFlow g J 0 (b • y)) ≤ 1 := by
  have ha : (0 : ℝ) ≤ 1 / 4 := by norm_num
  constructor
  · let z : Plane := ((3 / 2 : ℝ) * 9 ^ J) • basisVec 0
    have hz : ‖z‖ = 3 / 2 * 9 ^ J := by
      dsimp [z]
      rw [norm_smul, norm_basisVec, mul_one, Real.norm_of_nonneg (by positivity)]
    have hcancel : b • (b⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    have hcircle : ‖nestedFlow g J 0 z‖ = 3 / 2 :=
      norm_nestedFlow_circle g hJ 0 hz
    refine le_trans ?_ (ofReal_norm_le_supNorm hc (b⁻¹ • z))
    apply ENNReal.ofReal_le_ofReal
    change (3 / 8 : ℝ) ≤ ‖(1 / 4 : ℝ) • nestedFlow g J 0 (b • (b⁻¹ • z))‖
    rw [hcancel, norm_smul, Real.norm_of_nonneg ha, hcircle]
    norm_num
  · have hupper : ∀ y : Plane, ‖(1 / 4 : ℝ) • nestedFlow g J 0 (b • y)‖ ≤ 1 := by
      intro y
      rw [norm_smul, Real.norm_of_nonneg ha]
      linarith only [viscousDiscs_initial_upper g J (b • y)]
    have h := supNorm_le_ofReal hc hupper
    rw [ENNReal.ofReal_one] at h
    exact h

/-! ### Choosing the number of levels and the viscosity -/

lemma viscousDiscs_alignTime_pos (J : ℕ) : 0 < alignTime J := by
  unfold alignTime
  positivity

/-- Fix the number of levels before choosing the final time. At the alignment time
the speed bound holds for every sufficiently small positive viscosity. -/
lemma viscousDiscs_choose_level (g : Cutoff) (hG : GlobalMildSolutions)
    (hS : SmoothMildSolutions) (hP : VorticityMaximumPrinciple) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, d < J ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ δ / alignTime J ^ 2 →
        ∃ v : ℝ → Plane → Plane, IsMildSolution κ (nestedFlow g J 0) v ∧
          ∀ z : Plane, ‖z - centre J (J - d) (alignTime J)‖ ≤ 2 * 9 ^ (J - d) →
            (d : ℝ) - 13 / 4 ≤ ‖v (alignTime J) z‖ := by
  obtain ⟨δ, hδ, ε, hε, hclose⟩ := viscous_closeness g hG hS hP
  have hsmall : ∀ᶠ J : ℕ in atTop, ε J < 1 :=
    hε.eventually_lt_const one_pos
  obtain ⟨J, hJ, hεJ, hcloseJ⟩ :=
    ((eventually_gt_atTop d).and (hsmall.and hclose)).exists
  refine ⟨δ, hδ, J, hJ, ?_⟩
  intro κ hκ hκδ
  obtain ⟨v, hv, -⟩ :=
    hG κ hκ (nestedFlow g J 0) (nestedFlow_isBUC g J 0)
  refine ⟨v, hv, ?_⟩
  intro z hz
  have ht : alignTime J ∈ Icc 0 (alignTime J + 1) :=
    ⟨(viscousDiscs_alignTime_pos J).le, le_add_of_nonneg_right zero_le_one⟩
  have herr : ‖v (alignTime J) z - nestedFlow g J (alignTime J) z‖ ≤ 1 :=
    (hcloseJ κ hκ hκδ v hv (alignTime J) ht z).trans hεJ.le
  have hm : 1 ≤ J - d := by omega
  have hmJ : J - d ≤ J := Nat.sub_le J d
  have hlower := le_norm_nestedFlow_disc g hm hmJ hz
  rw [Nat.cast_sub hJ.le] at hlower
  have hdiff := norm_sub_norm_le (nestedFlow g J (alignTime J) z) (v (alignTime J) z)
  rw [norm_sub_rev] at hdiff
  linarith only [hlower, herr, hdiff]

/-- The spatial scale and the auxiliary viscosity for a prescribed final time. -/
lemma viscousDiscs_parameters {τ ν δ T : ℝ} (hτ : 0 < τ) (hν : 0 < ν)
    (hδ : 0 < δ) (hT : max 1 (16 * ν * τ ^ 3 / δ) ≤ T) :
    ∃ b κ : ℝ, 0 < b ∧ b ≤ 4 * τ ∧ 0 < κ ∧ κ ≤ δ / τ ^ 2 ∧
      κ * (1 / 4) / b = ν ∧ 1 / 4 * b * T = τ := by
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans hT
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have hlarge : 16 * ν * τ ^ 3 ≤ T * δ :=
    (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hT)
  refine ⟨4 * τ / T, 16 * ν * τ / T, by positivity, ?_, by positivity, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hT₀).2 (le_mul_of_one_le_right (by positivity) hT₁)
  · rw [div_le_div_iff₀ hT₀ (by positivity)]
    calc
      16 * ν * τ * τ ^ 2 = 16 * ν * τ ^ 3 := by ring
      _ ≤ T * δ := hlarge
      _ = δ * T := mul_comm _ _
  · rw [div_eq_iff (by positivity : 4 * τ / T ≠ 0)]
    ring
  · rw [mul_assoc, div_mul_cancel₀ _ hT₀.ne']
    ring

/-! ### The image of the disc under the spatial scaling -/

/-- The radius `9^{-d} T / (8π)` becomes half the radius scale of level `J - d`. -/
lemma viscousDiscs_radius {J d : ℕ} (hJ : d < J) {b T R : ℝ} (hb : 0 < b)
    (ht : 1 / 4 * b * T = alignTime J)
    (hR : R ≤ ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T) :
    b * R ≤ 1 / 2 * 9 ^ (J - d) := by
  have hpow : (9 : ℝ) ^ J = 9 ^ d * 9 ^ (J - d) := by
    rw [← pow_add, show d + (J - d) = J by omega]
  have hbt : b * T = 4 * alignTime J := by
    linarith only [ht]
  calc
    b * R ≤ b * (((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T) :=
      mul_le_mul_of_nonneg_left hR hb.le
    _ = ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * (b * T) := by ring
    _ = 1 / 2 * 9 ^ (J - d) := by
      rw [hbt, alignTime, hpow]
      field_simp [Real.pi_pos.ne'] <;> ring

/-- The rescaled disc about `b⁻¹ X₀` lies in the disc of level `m`. -/
lemma viscousDiscs_map_disc {J m : ℕ} (hmJ : m ≤ J) {t b R : ℝ}
    (hb : 0 < b) (hR : b * R ≤ 1 / 2 * 9 ^ m) {y : Plane}
    (hy : y ∈ Metric.closedBall (b⁻¹ • centre J 0 t) R) :
    ‖b • y - centre J m t‖ ≤ 2 * 9 ^ m := by
  rw [mem_closedBall_iff_norm] at hy
  have hnear : ‖b • y - centre J 0 t‖ ≤ 1 / 2 * 9 ^ m := by
    calc
      ‖b • y - centre J 0 t‖ = ‖b • (y - b⁻¹ • centre J 0 t)‖ := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
      _ = b * ‖y - b⁻¹ • centre J 0 t‖ := by
        rw [norm_smul, Real.norm_of_nonneg hb.le]
      _ ≤ b * R := mul_le_mul_of_nonneg_left hy hb.le
      _ ≤ _ := hR
  have hc : ‖centre J 0 t - centre J m t‖ ≤ 9 / 8 * 9 ^ m :=
    norm_centre_sub_le (Nat.zero_le m) hmJ t
  calc
    ‖b • y - centre J m t‖ =
        ‖(b • y - centre J 0 t) + (centre J 0 t - centre J m t)‖ := by
      congr 1
      abel
    _ ≤ 1 / 2 * 9 ^ m + 9 / 8 * 9 ^ m :=
      (norm_add_le _ _).trans (add_le_add hnear hc)
    _ ≤ 2 * 9 ^ m := by
      linarith [show (0 : ℝ) ≤ 9 ^ m by positivity]

/-- **Theorem 1.3 for `ν > 0`**, with the constant `c = 9^{-d}/(8π)`. -/
theorem discs_viscous (hG : GlobalMildSolutions) (hS : SmoothMildSolutions)
    (hP : VorticityMaximumPrinciple) {K : ℝ} (hK : 1 ≤ K)
    {d : ℕ} (hd : 13 / 4 + 4 * Real.sqrt K < d) {ν : ℝ} (hν : 0 < ν) :
    ∃ (T₀ : ℝ) (B : ℕ → ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∃ u₀ : Plane → Plane, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        (∀ x, divergence u₀ x = 0) ∧
        ENNReal.ofReal (3 / 8) ≤ supNorm u₀ ∧ supNorm u₀ ≤ 1 ∧
        (∀ m x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ B m) ∧
        ∃ u : ℝ → Plane → Plane, IsMildSolution ν u₀ u ∧
          ∀ R : ℝ, 0 < R → R ≤ ((9 : ℝ) ^ d)⁻¹ / (8 * Real.pi) * T →
            ∃ x, K < (Real.pi * R ^ 2)⁻¹ * ∫ y in Metric.closedBall x R, ‖u T y‖ ^ 2 := by
  obtain ⟨g⟩ := exists_cutoff
  obtain ⟨δ, hδ, J, hdJ, hlevel⟩ := viscousDiscs_choose_level g hG hS hP d
  have hJ : 1 ≤ J := by omega
  have htJ : 0 < alignTime J := viscousDiscs_alignTime_pos J
  obtain ⟨p, χ, hEuler⟩ := nestedFlow_compactEuler g hJ
  have hs : ContDiff ℝ ∞ (nestedFlow g J 0) := contDiff_nestedFlow g J 0
  have hc : HasCompactSupport (nestedFlow g J 0) :=
    hasCompactSupport_of_norm (r := 2 * 9 ^ J) fun x hx => (hEuler.support 0 x hx).1
  have hdiv : ∀ x, divergence (nestedFlow g J 0) x = 0 :=
    hEuler.solution.divergence_free 0
  -- Both the number of levels and the derivative bounds are fixed independently of T.
  obtain ⟨B, hB⟩ := viscousDiscs_derivatives hs hc (4 * alignTime J)
  obtain ⟨hL, hKL⟩ := viscousDiscs_threshold hK hd
  refine ⟨max 1 (16 * ν * alignTime J ^ 3 / δ), B, ?_⟩
  intro T hT
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans hT
  have hT₀ : 0 ≤ T := zero_le_one.trans hT₁
  obtain ⟨b, κ, hb, hbA, hκ, hκδ, hvisc, htime⟩ :=
    viscousDiscs_parameters htJ hν hδ hT
  -- Properties of the initial data.
  obtain ⟨hsm, hcomp, hdiv'⟩ :=
    viscousDiscs_regular hs hc hdiv (1 / 4 : ℝ) hb
  obtain ⟨hlo, hhi⟩ := viscousDiscs_supNorm g hJ hb hsm.continuous
  -- Solve with viscosity κ and rescale to viscosity ν.
  obtain ⟨v, hv, hlarge⟩ := hlevel κ hκ hκδ
  have ha : (0 : ℝ) < 1 / 4 := by norm_num
  have hu := IsMildSolution.rescale hκ ha hb hv
  rw [hvisc] at hu
  refine ⟨fun x => (1 / 4 : ℝ) • nestedFlow g J 0 (b • x),
    hsm, hcomp, hdiv', hlo, hhi, hB b hb hbA,
    fun t x => (1 / 4 : ℝ) • v (1 / 4 * b * t) (b • x), hu, ?_⟩
  intro R hR hRT
  have hcont : Continuous (fun y : Plane => (1 / 4 : ℝ) • v (1 / 4 * b * T) (b • y)) :=
    (hu.mem_space T hT₀).uniformContinuous.continuous
  have hR' : b * R ≤ 1 / 2 * 9 ^ (J - d) :=
    viscousDiscs_radius hdJ hb htime hRT
  refine ⟨b⁻¹ • centre J 0 (alignTime J), ?_⟩
  refine hKL.trans_le (viscousDiscs_mean_ge hcont hR hL ?_)
  intro y hy
  have hy' : ‖b • y - centre J (J - d) (alignTime J)‖ ≤ 2 * 9 ^ (J - d) :=
    viscousDiscs_map_disc (Nat.sub_le J d) hb hR' hy
  have hspeed : (d : ℝ) - 13 / 4 ≤ ‖v (alignTime J) (b • y)‖ :=
    hlarge (b • y) hy'
  change (1 / 4 : ℝ) * ((d : ℝ) - 13 / 4) ≤
    ‖(1 / 4 : ℝ) • v (1 / 4 * b * T) (b • y)‖
  rw [htime, norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_le_mul_of_nonneg_left hspeed ha.le

end NestedVortices
