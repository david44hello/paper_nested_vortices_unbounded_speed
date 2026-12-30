-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Oseen
public import NestedVortices.Defs

/-!
# Mild solutions: scaling, translation, and Lemma 5.2
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Changes of variables -/

private theorem mild_finrank : Module.finrank ℝ Plane = 2 :=
  finrank_euclideanSpace_fin

private theorem mild_integral_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 2) (F : E → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ y, F (b • y) ∂μ = (b ^ 2)⁻¹ * ∫ y, F y ∂μ := by
  have h := Measure.integral_comp_smul μ F b
  rw [hd, abs_of_pos (inv_pos.2 (pow_pos hb 2)), smul_eq_mul] at h
  exact h

private theorem mild_integral_smul (F : Plane → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ y, F (b • y) = (b ^ 2)⁻¹ * ∫ y, F y :=
  mild_integral_smul_aux (volume : Measure Plane) mild_finrank F hb

private theorem mild_integral_subst {g F : Plane → ℝ} {b C D : ℝ} (hb : 0 < b)
    (hD : C * (b ^ 2)⁻¹ = D) (hp : ∀ y, g y = C * F (b • y)) :
    ∫ y, g y = D * ∫ y, F y := by
  calc ∫ y, g y = ∫ y, C * F (b • y) := integral_congr_ae (Eventually.of_forall hp)
    _ = C * ∫ y, F (b • y) := integral_const_mul _ _
    _ = C * ((b ^ 2)⁻¹ * ∫ y, F y) := by rw [mild_integral_smul F hb]
    _ = D * ∫ y, F y := by rw [← mul_assoc, hD]

private theorem mild_setIntegral_smul (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ s in Ioo 0 t, F (c * s) = c⁻¹ * ∫ r in Ioo 0 (c * t), F r := by
  have h1 : ∫ r, (Ioo (0 : ℝ) (c * t)).indicator F r = ∫ r in Ioo 0 (c * t), F r :=
    integral_indicator measurableSet_Ioo
  have h3 : ∫ s, (Ioo (0 : ℝ) t).indicator (fun s => F (c * s)) s
      = ∫ s in Ioo 0 t, F (c * s) := integral_indicator measurableSet_Ioo
  have h2 : ∫ s, (Ioo (0 : ℝ) t).indicator (fun s => F (c * s)) s
      = ∫ s, (Ioo (0 : ℝ) (c * t)).indicator F (c * s) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (Ioo (0 : ℝ) t).indicator (fun s => F (c * s)) s
      = (Ioo (0 : ℝ) (c * t)).indicator F (c * s)
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · have hs' : c * s ∈ Ioo (0 : ℝ) (c * t) :=
        ⟨mul_pos hc hs.1, mul_lt_mul_of_pos_left hs.2 hc⟩
      rw [indicator_of_mem hs, indicator_of_mem hs']
    · have hs' : c * s ∉ Ioo (0 : ℝ) (c * t) := fun h =>
        hs ⟨(mul_pos_iff_of_pos_left hc).1 h.1, lt_of_mul_lt_mul_left h.2 hc.le⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs']
  have h4 : ∫ s, (Ioo (0 : ℝ) (c * t)).indicator F (c * s)
      = |c⁻¹| • ∫ r, (Ioo (0 : ℝ) (c * t)).indicator F r :=
    Measure.integral_comp_mul_left ((Ioo (0 : ℝ) (c * t)).indicator F) c
  calc ∫ s in Ioo 0 t, F (c * s)
      = ∫ s, (Ioo (0 : ℝ) t).indicator (fun s => F (c * s)) s := h3.symm
    _ = ∫ s, (Ioo (0 : ℝ) (c * t)).indicator F (c * s) := h2
    _ = |c⁻¹| • ∫ r, (Ioo (0 : ℝ) (c * t)).indicator F r := h4
    _ = c⁻¹ * ∫ r in Ioo 0 (c * t), F r := by
        rw [h1, abs_of_pos (inv_pos.2 hc), smul_eq_mul]

private theorem mild_setIntegral_subst {g F : ℝ → ℝ} {c t C D : ℝ} (hc : 0 < c)
    (hD : C * c⁻¹ = D) (hp : ∀ s ∈ Ioo (0 : ℝ) t, g s = C * F (c * s)) :
    ∫ s in Ioo 0 t, g s = D * ∫ r in Ioo 0 (c * t), F r := by
  calc ∫ s in Ioo 0 t, g s = ∫ s in Ioo 0 t, C * F (c * s) :=
        setIntegral_congr_fun measurableSet_Ioo (fun s hs => hp s hs)
    _ = C * ∫ s in Ioo 0 t, F (c * s) := integral_const_mul _ _
    _ = C * (c⁻¹ * ∫ r in Ioo 0 (c * t), F r) := by rw [mild_setIntegral_smul F hc t]
    _ = D * ∫ r in Ioo 0 (c * t), F r := by rw [← mul_assoc, hD]

private theorem mild_smul_apply (a : ℝ) (w : Plane) (j : Fin 2) : (a • w) j = a * w j := by
  simp

/-! ### The two terms of the integral equation under scaling -/

private theorem mild_heat_rescale {a b τ τ' : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (e : b ^ 2 * τ = τ') (x : Plane) (w : Plane → Plane) (j : Fin 2) :
    ∫ y, heatKernel τ (x - y) * (a • w (b • y)) j
      = a * ∫ y, heatKernel τ' (b • x - y) * w y j := by
  have h1 : b ^ 2 * (b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hb 2).ne'
  refine mild_integral_subst (F := fun y => heatKernel τ' (b • x - y) * w y j)
    (C := b ^ 2 * a) hb ?_ (fun y => ?_)
  · linear_combination a * h1
  · change heatKernel τ (x - y) * (a • w (b • y)) j
      = b ^ 2 * a * (heatKernel τ' (b • x - b • y) * w (b • y) j)
    have h := heatKernel_scale hb hτ (x - y)
    rw [e, smul_sub] at h
    rw [h, mild_smul_apply a (w (b • y)) j]
    linear_combination (-(heatKernel τ (x - y) * a * w (b • y) j)) * h1

private theorem mild_oseen_rescale {a b τ τ' : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (e : b ^ 2 * τ = τ') (x : Plane) (w : Plane → Plane) (j : Fin 2) :
    ∫ y, ∑ k, ∑ l, oseenKernel j k l τ (x - y) * ((a • w (b • y)) k * (a • w (b • y)) l)
      = a ^ 2 * b * ∫ y, ∑ k, ∑ l, oseenKernel j k l τ' (b • x - y) * (w y k * w y l) := by
  have h1 : b ^ 2 * (b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hb 2).ne'
  have h3 : b ^ 3 * (b ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hb 3).ne'
  refine mild_integral_subst
    (F := fun y => ∑ k, ∑ l, oseenKernel j k l τ' (b • x - y) * (w y k * w y l))
    (C := a ^ 2 * b ^ 3) hb ?_ (fun y => ?_)
  · linear_combination (a ^ 2 * b) * h1
  · change ∑ k, ∑ l, oseenKernel j k l τ (x - y) * ((a • w (b • y)) k * (a • w (b • y)) l)
      = a ^ 2 * b ^ 3 *
        ∑ k, ∑ l, oseenKernel j k l τ' (b • x - b • y) * (w (b • y) k * w (b • y) l)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := oseenKernel_scale j k l hb hτ (x - y)
    rw [e, smul_sub] at h
    have hk := mild_smul_apply a (w (b • y)) k
    have hl := mild_smul_apply a (w (b • y)) l
    rw [h, hk, hl]
    linear_combination
      (-(oseenKernel j k l τ (x - y) * a ^ 2 * w (b • y) k * w (b • y) l)) * h3

/-! ### The data space -/

private theorem mild_buc_rescale (a : ℝ) {b : ℝ} (hb : 0 < b) {v : Plane → Plane}
    (h : IsBUCDivergenceFree v) : IsBUCDivergenceFree (fun x => a • v (b • x)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : UniformContinuous (fun x : Plane => b • x) := uniformContinuous_id.const_smul b
    have h2 : UniformContinuous (fun x : Plane => v (b • x)) := h.uniformContinuous.comp h1
    exact h2.const_smul a
  · obtain ⟨M, hM⟩ := h.bounded
    refine ⟨|a| * M, fun x => ?_⟩
    change ‖a • v (b • x)‖ ≤ |a| * M
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg a)
  · intro φ hφ hc
    have hs : ContDiff ℝ ∞ (fun y : Plane => b⁻¹ • y) := contDiff_id.const_smul b⁻¹
    have hψ : ContDiff ℝ ∞ (fun y : Plane => φ (b⁻¹ • y)) := hφ.comp hs
    have hψc : HasCompactSupport (fun y : Plane => φ (b⁻¹ • y)) :=
      hc.comp_smul (inv_ne_zero hb.ne')
    have h0 := h.divergence_free _ hψ hψc
    have h1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    have hp : ∀ x : Plane, fderiv ℝ φ x (a • v (b • x))
        = a * b * (fun y : Plane =>
            fderiv ℝ (fun z : Plane => φ (b⁻¹ • z)) y (v y)) (b • x) := by
      intro x
      change fderiv ℝ φ x (a • v (b • x))
        = a * b * fderiv ℝ (fun z : Plane => φ (b⁻¹ • z)) (b • x) (v (b • x))
      have e : fderiv ℝ (fun z : Plane => φ (b⁻¹ • z)) (b • x)
          = b⁻¹ • fderiv ℝ φ (b⁻¹ • (b • x)) := fderiv_comp_smul b⁻¹
      rw [inv_smul_smul₀ hb.ne'] at e
      have e1 : fderiv ℝ φ x (a • v (b • x)) = a * fderiv ℝ φ x (v (b • x)) := by
        rw [map_smul, smul_eq_mul]
      have e2 : (b⁻¹ • fderiv ℝ φ x) (v (b • x)) = b⁻¹ * fderiv ℝ φ x (v (b • x)) := by
        first
          | rfl
          | simp
      rw [e1, e, e2]
      linear_combination (-(a * fderiv ℝ φ x (v (b • x)))) * h1
    exact (mild_integral_subst (F := fun y : Plane =>
      fderiv ℝ (fun z : Plane => φ (b⁻¹ • z)) y (v y)) hb rfl hp).trans
        (mul_eq_zero_of_right _ h0)

private theorem mild_buc_translate (c : Plane) {v : Plane → Plane}
    (h : IsBUCDivergenceFree v) : IsBUCDivergenceFree (fun x => v (x - c)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : UniformContinuous (fun x : Plane => x - c) :=
      uniformContinuous_id.sub uniformContinuous_const
    exact h.uniformContinuous.comp h1
  · obtain ⟨M, hM⟩ := h.bounded
    exact ⟨M, fun x => hM (x - c)⟩
  · intro φ hφ hc
    have hs : ContDiff ℝ ∞ (fun y : Plane => y + c) := contDiff_id.add contDiff_const
    have hψ : ContDiff ℝ ∞ (fun y : Plane => φ (y + c)) := hφ.comp hs
    have hψc : HasCompactSupport (fun y : Plane => φ (y + c)) := by
      have h2 := hc.comp_homeomorph (Homeomorph.addRight c)
      first
        | exact h2
        | simpa [Function.comp_def] using h2
    have h0 := h.divergence_free _ hψ hψc
    have h3 := integral_sub_right_eq_self (μ := (volume : Measure Plane))
      (fun y : Plane => fderiv ℝ (fun z : Plane => φ (z + c)) y (v y)) c
    refine Eq.trans ?_ (h3.trans h0)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change fderiv ℝ φ x (v (x - c))
      = fderiv ℝ (fun z : Plane => φ (z + c)) (x - c) (v (x - c))
    have e : fderiv ℝ (fun z : Plane => φ (z + c)) (x - c) = fderiv ℝ φ (x - c + c) :=
      fderiv_comp_add_right c
    rw [e, sub_add_cancel]

private theorem mild_integral_translate (F : Plane → Plane → ℝ) (x c : Plane) :
    ∫ y, F (x - y) (y - c) = ∫ y, F (x - c - y) y := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure Plane))
    (fun y : Plane => F (x - c - y) y) c
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change F (x - y) (y - c) = F (x - c - (y - c)) (y - c)
  rw [sub_sub_sub_cancel_right]

/-! ### Continuity in time under scaling -/

lemma mild_tendsto_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Tendsto (fun s : ℝ => c * s) (𝓝[Ici (0 : ℝ)] t) (𝓝[Ici (0 : ℝ)] (c * t)) :=
  (continuous_const_mul c).continuousWithinAt.tendsto_nhdsWithin fun _ hs =>
    mul_nonneg hc.le hs

/-- If `u` is a mild solution with viscosity `ν`, then `a u(bx, abt)` is one with viscosity
`νa/b`. -/
theorem IsMildSolution.rescale {ν a b : ℝ} (hν : 0 < ν) (ha : 0 < a) (hb : 0 < b)
    {u₀ : Plane → Plane} {u : ℝ → Plane → Plane} (h : IsMildSolution ν u₀ u) :
    IsMildSolution (ν * a / b) (fun x => a • u₀ (b • x))
      (fun t x => a • u (a * b * t) (b • x)) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x
    change a • u (a * b * 0) (b • x) = a • u₀ (b • x)
    rw [mul_zero, h.initial]
  · intro t ht
    exact mild_buc_rescale a hb (h.mem_space (a * b * t) (mul_nonneg hab.le ht))
  · intro t ht
    have hu := Metric.tendstoUniformly_iff.1
      (h.continuous (a * b * t) (mul_nonneg hab.le ht))
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [(mild_tendsto_mul hab t).eventually (hu (ε / a) (div_pos hε ha))]
      with s hs x
    change dist (a • u (a * b * t) (b • x)) (a • u (a * b * s) (b • x)) < ε
    have h1 : dist (u (a * b * t) (b • x)) (u (a * b * s) (b • x)) < ε / a := hs (b • x)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ha]
    exact (lt_div_iff₀' ha).1 h1
  · intro t ht x j
    have hT : 0 < a * b * t := mul_pos hab ht
    have hc : 0 < ν * a / b := div_pos (mul_pos hν ha) hb
    have h0 := h.integral_equation (a * b * t) hT (b • x) j
    have H1 : ∫ y, heatKernel (ν * a / b * t) (x - y) * (a • u₀ (b • y)) j
        = a * ∫ y, heatKernel (ν * (a * b * t)) (b • x - y) * u₀ y j := by
      refine mild_heat_rescale hb (mul_pos hc ht) ?_ x u₀ j
      rw [div_eq_mul_inv]
      linear_combination (ν * a * b * t) * hbb
    have H2 : ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * a / b * (t - s)) (x - y)
            * ((a • u (a * b * s) (b • y)) k * (a • u (a * b * s) (b • y)) l)
        = a * ∫ r in Ioo 0 (a * b * t), ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (a * b * t - r)) (b • x - y) * (u r y k * u r y l) := by
      refine mild_setIntegral_subst
        (F := fun r => ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (a * b * t - r)) (b • x - y) * (u r y k * u r y l))
        (C := a ^ 2 * b) hab ?_ (fun s hs => ?_)
      · have h1 : a * b * (a * b)⁻¹ = 1 := mul_inv_cancel₀ hab.ne'
        linear_combination a * h1
      · refine mild_oseen_rescale hb (mul_pos hc (sub_pos.2 hs.2)) ?_ x (u (a * b * s)) j
        rw [div_eq_mul_inv]
        linear_combination (ν * a * b * (t - s)) * hbb
    change (a • u (a * b * t) (b • x)) j
      = (∫ y, heatKernel (ν * a / b * t) (x - y) * (a • u₀ (b • y)) j)
        - ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * a / b * (t - s)) (x - y)
            * ((a • u (a * b * s) (b • y)) k * (a • u (a * b * s) (b • y)) l)
    rw [H1, H2, mild_smul_apply a (u (a * b * t) (b • x)) j, h0, mul_sub]

theorem IsMildSolution.translate {ν : ℝ} {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (h : IsMildSolution ν u₀ u) (c : Plane) :
    IsMildSolution ν (fun x => u₀ (x - c)) (fun t x => u t (x - c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x
    change u 0 (x - c) = u₀ (x - c)
    rw [h.initial]
  · intro t ht
    exact mild_buc_translate c (h.mem_space t ht)
  · intro t ht
    exact (h.continuous t ht).comp (fun x : Plane => x - c)
  · intro t ht x j
    have h0 := h.integral_equation t ht (x - c) j
    have H1 : ∫ y, heatKernel (ν * t) (x - y) * u₀ (y - c) j
        = ∫ y, heatKernel (ν * t) (x - c - y) * u₀ y j :=
      mild_integral_translate (fun z y => heatKernel (ν * t) z * u₀ y j) x c
    have H2 : ∀ s : ℝ, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - y) * (u s (y - c) k * u s (y - c) l)
        = ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - c - y) * (u s y k * u s y l) := fun s =>
      mild_integral_translate
        (fun z y => ∑ k, ∑ l, oseenKernel j k l (ν * (t - s)) z * (u s y k * u s y l)) x c
    have H3 : ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - y) * (u s (y - c) k * u s (y - c) l)
        = ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - c - y) * (u s y k * u s y l) :=
      setIntegral_congr_fun measurableSet_Ioo (fun s _ => H2 s)
    change u t (x - c) j
      = (∫ y, heatKernel (ν * t) (x - y) * u₀ (y - c) j)
        - ∫ s in Ioo 0 t, ∫ y, ∑ k, ∑ l,
          oseenKernel j k l (ν * (t - s)) (x - y) * (u s (y - c) k * u s (y - c) l)
    rw [h0, H1, H3]

end NestedVortices
