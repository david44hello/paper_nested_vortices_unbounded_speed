-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Defs
public import NestedVortices.MildL2

/-!
# Lemma 5.2: mild solutions depend locally on their data

The difference of the two solutions is estimated with the weight `(1 + |x - a|)^{1/2}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- Measurability of the integrand of the integral equation in the time and in space. -/
lemma mildLocal_aestronglyMeasurable {ν : ℝ} (hν : 0 < ν) {u₀ : Plane → Plane}
    {u : ℝ → Plane → Plane} (h : IsMildSolution ν u₀ u) (t : ℝ) (x : Plane) (j : Fin 2) :
    AEStronglyMeasurable (fun z : ℝ × Plane => duhamelIntegrand ν u t x j z.1 z.2)
      ((volume.restrict (Ioo 0 t)).prod volume) := by
  have hr : (volume.restrict (Ioo 0 t)).prod (volume : Measure Plane)
      = (volume.prod volume).restrict (Ioo 0 t ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hms : MeasurableSet (Ioo 0 t ×ˢ (univ : Set Plane)) := measurableSet_Ioo.prod .univ
  have hu : ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ioo 0 t ×ˢ univ) :=
    h.continuousOn.mono (prod_mono (fun s hs => le_of_lt hs.1) Subset.rfl)
  have hk : ∀ k : Fin 2, AEStronglyMeasurable (fun z : ℝ × Plane => u z.1 z.2 k)
      ((volume.prod volume).restrict (Ioo 0 t ×ˢ univ)) := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).continuous.comp_continuousOn
      hu).aestronglyMeasurable hms
  have hK : ∀ k l : Fin 2, AEStronglyMeasurable
      (fun z : ℝ × Plane => oseenKernel j k l (ν * (t - z.1)) (x - z.2))
      ((volume.prod volume).restrict (Ioo 0 t ×ˢ univ)) := by
    intro k l
    have h1 : Measurable fun z : ℝ × Plane => (Ioi (0 : ℝ)).indicator
        (fun τ => oseenKernel j k l τ (x - z.2)) (ν * (t - z.1)) :=
      (measurable_oseenKernel j k l).comp
        ((measurable_const.mul (measurable_const.sub measurable_fst)).prodMk
          (measurable_const.sub measurable_snd))
    refine h1.aestronglyMeasurable.congr ((ae_restrict_iff' hms).2 (ae_of_all _ fun z hz => ?_))
    exact indicator_of_mem (mem_Ioi.2 (mul_pos hν (sub_pos.2 hz.1.2))) _
  rw [hr]
  unfold duhamelIntegrand
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun l _ => (hK k l).mul ((hk k).mul (hk l))

/-- Integrability of the integrand of the integral equation, first in space and then in time. -/
lemma mildLocal_integrable {ν : ℝ} (hν : 0 < ν) {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) {t : ℝ} {M : ℝ} (hM : ∀ s ∈ Icc 0 t, ∀ y, ‖u s y‖ ≤ M)
    (x : Plane) (j : Fin 2) :
    (∀ᵐ s ∂(volume.restrict (Ioo 0 t)), Integrable (duhamelIntegrand ν u t x j s) volume) ∧
      IntegrableOn (fun s => ∫ y, duhamelIntegrand ν u t x j s y) (Ioo 0 t) volume := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_oseenKernel_le
  have hmeas := mildLocal_aestronglyMeasurable hν h t x j
  have hpt : ∀ s ∈ Ioo 0 t, ∀ y, ‖duhamelIntegrand ν u t x j s y‖
      ≤ 4 * C * M ^ 2 * (Real.sqrt (ν * (t - s)) ^ (-3 : ℝ)
        * (1 + ‖(Real.sqrt (ν * (t - s)))⁻¹ • (x - y)‖) ^ (-3 : ℝ)) := by
    intro s hs y
    have hσ : 0 < Real.sqrt (ν * (t - s)) := Real.sqrt_pos.2 (mul_pos hν (sub_pos.2 hs.2))
    rw [Real.norm_eq_abs, ← mildWeight_rpow_eq hσ (x - y) 3]
    have h1 := mildL2_integrand_le hν hC u hs.2 x y j
    have h2 : ‖u s y‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM s ⟨hs.1.le, hs.2.le⟩ y) 2
    have h3 : 0 ≤ (‖x - y‖ + Real.sqrt (ν * (t - s))) ^ (-3 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    calc _ ≤ _ := h1
      _ ≤ 4 * C * (‖x - y‖ + Real.sqrt (ν * (t - s))) ^ (-3 : ℝ) * M ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) h3)
      _ = _ := by ring
  have hslice : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      AEStronglyMeasurable (duhamelIntegrand ν u t x j s) volume := hmeas.prodMk_left
  constructor
  · filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with s hs1 hs
    have hσ : 0 < Real.sqrt (ν * (t - s)) := Real.sqrt_pos.2 (mul_pos hν (sub_pos.2 hs.2))
    exact (((mildWeight_dilate (p := 3) (by norm_num) hσ x).1.const_mul _).const_mul _).mono' hs1
      (ae_of_all _ (hpt s hs))
  · obtain ⟨hti, -⟩ := mildWeight_time (a := 1 / 2) (κ := 1) (by norm_num) one_pos t
    refine (hti.const_mul (4 * C * M ^ 2 * planeInt 3 * (Real.sqrt ν)⁻¹ * Real.exp t)).mono'
      hmeas.integral_prod_right'
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_))
    have hts : 0 < t - s := sub_pos.2 hs.2
    have hσ : 0 < Real.sqrt (ν * (t - s)) := Real.sqrt_pos.2 (mul_pos hν hts)
    obtain ⟨hdi, hdv⟩ := mildWeight_dilate (p := 3) (by norm_num) hσ x
    have h1 := norm_integral_le_of_norm_le ((hdi.const_mul _).const_mul _)
      (ae_of_all _ (hpt s hs))
    rw [integral_const_mul, integral_const_mul, hdv] at h1
    refine h1.trans ?_
    have h2 : Real.sqrt (ν * (t - s)) ^ (-3 : ℝ) * (Real.sqrt (ν * (t - s)) ^ 2 * planeInt 3)
        = (Real.sqrt ν)⁻¹ * (t - s) ^ ((1 : ℝ) / 2 - 1) * planeInt 3 := by
      have h3 : Real.sqrt (ν * (t - s)) ^ (-3 : ℝ) * Real.sqrt (ν * (t - s)) ^ 2
          = (Real.sqrt (ν * (t - s)))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hσ, ← Real.rpow_neg_one]
        norm_num
      have h4 : (Real.sqrt (ν * (t - s)))⁻¹ = (Real.sqrt ν)⁻¹ * (t - s) ^ ((1 : ℝ) / 2 - 1) := by
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hts.le,
          ← Real.sqrt_eq_rpow, ← mul_inv, Real.sqrt_mul hν.le]
      rw [← mul_assoc, h3, h4]
    have h5 : 1 ≤ Real.exp t * Real.exp (-(1 * (t - s))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith only [hs.1])
    have hP := planeInt_nonneg 3
    have h6 : 0 ≤ 4 * C * M ^ 2 * ((Real.sqrt ν)⁻¹ * (t - s) ^ ((1 : ℝ) / 2 - 1) * planeInt 3) := by
      positivity
    rw [h2]
    calc _ ≤ 4 * C * M ^ 2 * ((Real.sqrt ν)⁻¹ * (t - s) ^ ((1 : ℝ) / 2 - 1) * planeInt 3)
          * (Real.exp t * Real.exp (-(1 * (t - s)))) := le_mul_of_one_le_right h6 h5
      _ = _ := by ring

/-- The difference of two solutions, component by component. -/
lemma mildLocal_component_le {ν : ℝ} (hν : 0 < ν) {u₀ v₀ : Plane → Plane}
    {u v : ℝ → Plane → Plane} (hu : IsMildSolution ν u₀ u) (hv : IsMildSolution ν v₀ v)
    {t : ℝ} (ht : 0 < t) (x : Plane) (j : Fin 2) :
    |u t x j - v t x j| ≤ |∫ y, heatKernel (ν * t) (x - y) * (u₀ y j - v₀ y j)|
      + |∫ s in Ioo 0 t, ∫ y,
          (duhamelIntegrand ν u t x j s y - duhamelIntegrand ν v t x j s y)| := by
  obtain ⟨M, hM0, hM⟩ := hu.exists_bound t
  obtain ⟨M', hM0', hM'⟩ := hv.exists_bound t
  obtain ⟨iu, ju⟩ := mildLocal_integrable hν hu hM x j
  obtain ⟨iv, jv⟩ := mildLocal_integrable hν hv hM' x j
  have hheat : ∀ {w₀ : Plane → Plane}, IsBUCDivergenceFree w₀ →
      Integrable (fun y => heatKernel (ν * t) (x - y) * w₀ y j) volume := by
    intro w₀ hw
    obtain ⟨B, hB⟩ := hw.bounded
    have hG : Integrable (fun y => heatKernel (ν * t) (x - y)) volume :=
      (integrable_heatKernel (mul_pos hν ht)).comp_sub_left x
    exact hG.mul_bdd ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).continuous.comp
      hw.uniformContinuous.continuous).aestronglyMeasurable
      (ae_of_all _ fun y => (norm_apply_le (w₀ y) j).trans (hB y))
  have hu0 : IsBUCDivergenceFree u₀ := by
    rw [← hu.initial]; exact hu.mem_space 0 le_rfl
  have hv0 : IsBUCDivergenceFree v₀ := by
    rw [← hv.initial]; exact hv.mem_space 0 le_rfl
  have h1 : ∫ y, heatKernel (ν * t) (x - y) * (u₀ y j - v₀ y j)
      = (∫ y, heatKernel (ν * t) (x - y) * u₀ y j)
        - ∫ y, heatKernel (ν * t) (x - y) * v₀ y j := by
    rw [← integral_sub (hheat hu0) (hheat hv0)]
    exact integral_congr_ae (ae_of_all _ fun y => mul_sub _ _ _)
  have h2 : ∫ s in Ioo 0 t, ∫ y, (duhamelIntegrand ν u t x j s y - duhamelIntegrand ν v t x j s y)
      = (∫ s in Ioo 0 t, ∫ y, duhamelIntegrand ν u t x j s y)
        - ∫ s in Ioo 0 t, ∫ y, duhamelIntegrand ν v t x j s y := by
    rw [← integral_sub ju jv]
    refine integral_congr_ae ?_
    filter_upwards [iu, iv] with s hs1 hs2
    exact integral_sub hs1 hs2
  have h3 : u t x j - v t x j
      = (∫ y, heatKernel (ν * t) (x - y) * (u₀ y j - v₀ y j))
        - ∫ s in Ioo 0 t, ∫ y,
          (duhamelIntegrand ν u t x j s y - duhamelIntegrand ν v t x j s y) := by
    rw [h1, h2, hu.integral_equation t ht x j, hv.integral_equation t ht x j]
    unfold duhamelIntegrand
    ring
  rw [h3]
  exact abs_sub _ _

lemma mildLocal_integrand_le {C ν : ℝ} (hν : 0 < ν)
    (hC : ∀ (j k l : Fin 2) (t : ℝ), 0 < t → ∀ x : Plane,
      |oseenKernel j k l t x| ≤ C * (‖x‖ + Real.sqrt t) ^ (-3 : ℝ))
    {u v : ℝ → Plane → Plane} {t s M : ℝ} (hs : s < t) (x y : Plane) (j : Fin 2)
    (hu : ‖u s y‖ ≤ M) (hv : ‖v s y‖ ≤ M) :
    |duhamelIntegrand ν u t x j s y - duhamelIntegrand ν v t x j s y|
      ≤ 4 * C * (‖x - y‖ + Real.sqrt (ν * (t - s))) ^ (-3 : ℝ) * (2 * M * ‖u s y - v s y‖) := by
  have h1 : duhamelIntegrand ν u t x j s y - duhamelIntegrand ν v t x j s y
      = ∑ k, ∑ l, oseenKernel j k l (ν * (t - s)) (x - y)
        * (u s y k * u s y l - v s y k * v s y l) := by
    unfold duhamelIntegrand
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [h1]
  refine mildWeight_tensor_le hC j (mul_pos hν (sub_pos.2 hs)) (x - y) fun k l => ?_
  have hd : ∀ i : Fin 2, |u s y i - v s y i| ≤ ‖u s y - v s y‖ := fun i =>
    norm_apply_le (u s y - v s y) i
  have h2 : u s y k * u s y l - v s y k * v s y l
      = u s y k * (u s y l - v s y l) + (u s y k - v s y k) * v s y l := by ring
  have hM : 0 ≤ M := (norm_nonneg _).trans hu
  rw [h2]
  calc _ ≤ |u s y k * (u s y l - v s y l)| + |(u s y k - v s y k) * v s y l| := abs_add_le _ _
    _ ≤ M * ‖u s y - v s y‖ + ‖u s y - v s y‖ * M := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul ((norm_apply_le _ _).trans hu) (hd l) (abs_nonneg _) hM)
          (mul_le_mul (hd k) ((norm_apply_le _ _).trans hv) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- **Lemma 5.2.** Two mild solutions with viscosity one whose data are bounded by four and agree on
a large disc about `a` differ little on smaller discs about `a`. -/
theorem mild_local_comparison (hB : LinearVelocityBound) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₀ v₀ : Plane → Plane) (u v : ℝ → Plane → Plane) (a : Plane) (R' : ℝ),
      0 ≤ R' → IsBUCDivergenceFree u₀ → IsBUCDivergenceFree v₀ →
      (∀ x, ‖u₀ x‖ ≤ 4) → (∀ x, ‖v₀ x‖ ≤ 4) → (∀ x, ‖x - a‖ ≤ R' → u₀ x = v₀ x) →
      IsMildSolution 1 u₀ u → IsMildSolution 1 v₀ v →
      ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Icc 0 T, ∀ x, ‖x - a‖ ≤ R →
        ‖u t x - v t x‖ ≤ C * Real.sqrt (1 + R) / Real.sqrt (1 + R') := by
  obtain ⟨K, hK1, hK⟩ := hB
  let M : ℝ := K * 4 * (1 + 4 ^ 2 * T / 1)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_abs_oseenKernel_le
  obtain ⟨H, hH1, hH⟩ := mildWeight_heat (ν := 1) one_pos T
  obtain ⟨κ, hκ, hD⟩ := mildWeight_duhamel (ν := 1) (T := T) one_pos (N := 4 * C * (2 * M))
    (by positivity)
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  refine ⟨2 * (2 * (H * 8)) * Real.exp (κ * T), by positivity, ?_⟩
  intro u₀ v₀ u v a R' hR' hu0 hv0 hu4 hv4 hagree hu hv R hR t ht x hx
  have hbound : ∀ {w₀ : Plane → Plane} {w : ℝ → Plane → Plane}, IsBUCDivergenceFree w₀ →
      IsMildSolution 1 w₀ w → (∀ x, ‖w₀ x‖ ≤ 4) → ∀ s ∈ Icc 0 T, ∀ y, ‖w s y‖ ≤ M := by
    intro w₀ w h1 h2 h3 s hs y
    refine (hK 1 one_pos w₀ w h1 h2 4 h3 s hs.1 y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hs.2
    simp only [div_one]
    linarith only [this]
  have huM := hbound hu0 hu hu4
  have hvM := hbound hv0 hv hv4
  -- the weight
  let W : Plane → ℝ := fun y => (1 + ‖y - a‖) ^ (1 / 2 : ℝ)
  have hW1 : ∀ y, 1 ≤ W y := fun y =>
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  have hW0 : ∀ y, 0 ≤ W y := fun y => zero_le_one.trans (hW1 y)
  have hsubp : ∀ p : ℝ, 1 / 2 ≤ p → ∀ y z, W z ≤ W y * (1 + ‖y - z‖) ^ p := by
    intro p hp y z
    have h1 : 1 + ‖z - a‖ ≤ (1 + ‖y - a‖) * (1 + ‖y - z‖) := by
      have h2 := mildL2_one_add_le (z - a) (y - a)
      rwa [show z - a - (y - a) = -(y - z) by abel, norm_neg] at h2
    calc W z ≤ ((1 + ‖y - a‖) * (1 + ‖y - z‖)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = W y * (1 + ‖y - z‖) ^ (1 / 2 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ W y * (1 + ‖y - z‖) ^ p := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) hp) (hW0 y)
  have hs' : 0 < Real.sqrt (1 + R') := Real.sqrt_pos.2 (by positivity)
  let A : ℝ := 8 / Real.sqrt (1 + R')
  have hA : 0 ≤ A := by positivity
  have hdata : ∀ y, ‖u₀ y - v₀ y‖ ≤ A * W y := by
    intro y
    rcases le_or_gt ‖y - a‖ R' with h1 | h1
    · rw [hagree y h1, sub_self, norm_zero]
      exact mul_nonneg hA (hW0 y)
    · have h2 : Real.sqrt (1 + R') ≤ W y := by
        change _ ≤ (1 + ‖y - a‖) ^ (1 / 2 : ℝ)
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (by linarith only [h1])
      calc ‖u₀ y - v₀ y‖ ≤ ‖u₀ y‖ + ‖v₀ y‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith only [hu4 y, hv4 y]
        _ = A * Real.sqrt (1 + R') := by
            simp only [A]
            rw [div_mul_cancel₀ _ hs'.ne']
        _ ≤ A * W y := mul_le_mul_of_nonneg_left h2 hA
  have hiter := mildWeight_iterate (D := fun s y => ‖u s y - v s y‖) (wt := W) (κ := κ)
    (A := 2 * (H * A)) (S₀ := 2 * M) (T := T) (by positivity) (by positivity) hW0
    (fun s hs y => by
      have h1 : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ.le hs.1)
      calc ‖u s y - v s y‖ ≤ ‖u s y‖ + ‖v s y‖ := norm_sub_le _ _
        _ ≤ 2 * M * 1 := by linarith only [huM s hs y, hvM s hs y]
        _ ≤ 2 * M * (Real.exp (κ * s) * W y) := mul_le_mul_of_nonneg_left
            (one_le_mul_of_one_le_of_one_le h1 (hW1 y)) (by positivity)
        _ = _ := by ring)
    (fun S hS hb s hs y => by
      have he : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ.le hs.1)
      have hcomp : ∀ j, |(u s y - v s y) j| ≤ (H * A + S / 4) * Real.exp (κ * s) * W y := by
        intro j
        rcases hs.1.eq_or_lt with h0 | h0
        · rw [← h0, hu.initial, hv.initial, mul_zero, Real.exp_zero, mul_one]
          refine (norm_apply_le _ _).trans ((hdata y).trans
            (mul_le_mul_of_nonneg_right ?_ (hW0 y)))
          have h1 : A ≤ H * A := le_mul_of_one_le_left hA hH1
          linarith only [h1, hS]
        · have h1 := hH W hW0 (hsubp (5 / 4) (by norm_num)) s ⟨h0, hs.2⟩ y
            (fun z => u₀ z j - v₀ z j) A hA
            fun z => (norm_apply_le (u₀ z - v₀ z) j).trans (hdata z)
          have h2 := hD W hW0 (hsubp (3 / 4) (by norm_num)) s ⟨h0, hs.2⟩ y S
            (fun σ z => duhamelIntegrand 1 u s y j σ z - duhamelIntegrand 1 v s y j σ z) hS
            fun σ hσ z => by
              have hσT : σ ∈ Icc 0 T := ⟨hσ.1.le, hσ.2.le.trans hs.2⟩
              have h3 := mildLocal_integrand_le one_pos hC hσ.2 y z j (huM σ hσT z) (hvM σ hσT z)
              have h4 : 2 * M * ‖u σ z - v σ z‖ ≤ 2 * M * (S * Real.exp (κ * σ) * W z) :=
                mul_le_mul_of_nonneg_left (hb σ hσT z) (by positivity)
              have h5 : 0 ≤ 4 * C * (‖y - z‖ + Real.sqrt (1 * (s - σ))) ^ (-3 : ℝ) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
              refine h3.trans ((mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq ?_))
              ring
          have h6 : H * A * W y ≤ H * A * Real.exp (κ * s) * W y :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) (hW0 y)
          calc |(u s y - v s y) j| ≤ _ := mildLocal_component_le one_pos hu hv h0 y j
            _ ≤ H * A * W y + S / 4 * Real.exp (κ * s) * W y := add_le_add h1 h2
            _ ≤ H * A * Real.exp (κ * s) * W y + S / 4 * Real.exp (κ * s) * W y :=
              add_le_add h6 le_rfl
            _ = _ := by ring
      calc ‖u s y - v s y‖ ≤ |(u s y - v s y) 0| + |(u s y - v s y) 1| := mildWeight_norm_le _
        _ ≤ (H * A + S / 4) * Real.exp (κ * s) * W y
            + (H * A + S / 4) * Real.exp (κ * s) * W y := add_le_add (hcomp 0) (hcomp 1)
        _ = _ := by ring)
    t ht x
  have hWR : W x ≤ Real.sqrt (1 + R) := by
    change (1 + ‖x - a‖) ^ (1 / 2 : ℝ) ≤ _
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith only [hx])
  have heT : Real.exp (κ * t) ≤ Real.exp (κ * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hκ.le)
  calc ‖u t x - v t x‖ ≤ 2 * (2 * (H * A)) * Real.exp (κ * t) * W x := hiter
    _ ≤ 2 * (2 * (H * A)) * Real.exp (κ * T) * Real.sqrt (1 + R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heT (by positivity)) hWR (hW0 x) (by positivity)
    _ = _ := by
        simp only [A]
        ring

end NestedVortices
