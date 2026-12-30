-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Two facts on functions of time

The product rule for two primitives, and a function with vanishing weak derivative that tends to
zero at the initial time vanishes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NestedVortices

/-- The product rule for two primitives. -/
lemma primitive_mul {F G : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hF : IntegrableOn F (Ioc 0 t) volume)
    (hG : IntegrableOn G (Ioc 0 t) volume) :
    (∫ s in Ioc 0 t, F s * ∫ r in Ioc 0 s, G r) + ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, F r) * G s
      = (∫ s in Ioc 0 t, F s) * ∫ s in Ioc 0 t, G s := by
  have hFi : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hF
  have hGi : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hG
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have aF := hFi.absolutelyContinuousOnInterval_intervalIntegral h0
  have aG := hGi.absolutelyContinuousOnInterval_intervalIntegral h0
  have h1 := aF.integral_deriv_mul_eq_sub aG
  have i1 : IntervalIntegrable (fun s => F s * ∫ r in (0 : ℝ)..s, G r) volume 0 t :=
    hFi.mul_continuousOn aG.continuousOn
  have i2 : IntervalIntegrable (fun s => (∫ r in (0 : ℝ)..s, F r) * G s) volume 0 t :=
    hGi.continuousOn_mul aF.continuousOn
  have h2 : ∫ s in (0 : ℝ)..t, (deriv (fun x => ∫ r in (0 : ℝ)..x, F r) s * (∫ r in (0 : ℝ)..s, G r)
        + (∫ r in (0 : ℝ)..s, F r) * deriv (fun x => ∫ r in (0 : ℝ)..x, G r) s)
      = ∫ s in (0 : ℝ)..t, (F s * (∫ r in (0 : ℝ)..s, G r) + (∫ r in (0 : ℝ)..s, F r) * G s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hFi.ae_hasDerivAt_integral, hGi.ae_hasDerivAt_integral] with s hs1 hs2 hs
    have hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
    rw [(hs1 hs' 0 h0).deriv, (hs2 hs' 0 h0).deriv]
  rw [h2, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_same, zero_mul,
    sub_zero] at h1
  have h3 : ∀ {u : ℝ → ℝ}, ∫ s in Ioc 0 t, u s = ∫ s in (0 : ℝ)..t, u s := fun {u} =>
    (intervalIntegral.integral_of_le ht).symm
  have h4 : ∫ s in Ioc 0 t, F s * ∫ r in Ioc 0 s, G r
      = ∫ s in Ioc 0 t, F s * ∫ r in (0 : ℝ)..s, G r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change F s * ∫ r in Ioc 0 s, G r = F s * ∫ r in (0 : ℝ)..s, G r
    rw [intervalIntegral.integral_of_le hs.1.le]
  have h5 : ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, F r) * G s
      = ∫ s in Ioc 0 t, (∫ r in (0 : ℝ)..s, F r) * G s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change (∫ r in Ioc 0 s, F r) * G s = (∫ r in (0 : ℝ)..s, F r) * G s
    rw [intervalIntegral.integral_of_le hs.1.le]
  rw [h4, h5, h3, h3, h3, h3]
  exact h1

/-- The primitive of a test function with integral zero is a test function. -/
lemma exists_primitive {T : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {K : Set ℝ} (hK : IsCompact K)
    (hKn : K.Nonempty) (hKT : K ⊆ Ioo 0 T) (hs : ∀ s, s ∉ K → φ s = 0) (h0 : ∫ s, φ s = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioo 0 T ∧ deriv η = φ := by
  obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hKn
  obtain ⟨c, hcK, hc⟩ := hK.exists_isGreatest hKn
  have ha0 := (hKT haK).1
  have hcT := (hKT hcK).2
  have hder : ∀ s, HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, φ r) (φ s) s := fun s =>
    (hφ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hd : deriv (fun x => ∫ r in (0 : ℝ)..x, φ r) = φ := funext fun s => (hder s).deriv
  have hsupp : Function.support (fun x => ∫ r in (0 : ℝ)..x, φ r) ⊆ Icc a c := by
    intro s hs1
    by_contra hs2
    refine hs1 ?_
    change ∫ r in (0 : ℝ)..s, φ r = 0
    rw [mem_Icc, not_and_or, not_le, not_le] at hs2
    rcases hs2 with hs2 | hs2
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_]
      · simp
      · refine hs r fun hrK => ?_
        have h1 : a ≤ r := ha hrK
        have h2 : r ≤ max 0 s := (mem_uIcc.1 hr).elim (fun h => h.2.trans (le_max_right _ _))
          fun h => h.2.trans (le_max_left _ _)
        exact absurd (h1.trans h2) (not_le.2 (max_lt ha0 hs2))
    · rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro r hr
      have hrK : r ∈ K := by
        by_contra hn
        exact hr (hs r hn)
      exact ⟨(hKT hrK).1, (hc hrK).trans hs2.le⟩
  have hts : tsupport (fun x => ∫ r in (0 : ℝ)..x, φ r) ⊆ Icc a c :=
    closure_minimal hsupp isClosed_Icc
  refine ⟨fun x => ∫ r in (0 : ℝ)..x, φ r, ?_, isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) hts, fun s hs => ⟨ha0.trans_le (hts hs).1, (hts hs).2.trans_lt hcT⟩, hd⟩
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun s => (hder s).differentiableAt, hφ⟩

/-- A function of time with vanishing weak derivative that tends to zero at the initial time
vanishes. -/
lemma ae_zero_of_weak_deriv {h : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hi : IntegrableOn h (Ioc 0 T) volume)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ s in Ioc 0 T, deriv η s * h s = 0)
    (h0 : Tendsto h (𝓝[>] (0 : ℝ) ⊓ ae volume) (𝓝 0)) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), h s = 0 := by
  have key : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ioo 0 T →
      ∫ s in Ioc 0 T, ζ s * h s = 0 := by
    intro ζ hζ hζc hζT
    have hle : ∀ ε : ℝ, 0 < ε → |∫ s in Ioc 0 T, ζ s * h s| ≤ |∫ s, ζ s| * ε := by
      intro ε hε
      have h1 : {s | |h s| ≤ ε} ∈ 𝓝[>] (0 : ℝ) ⊓ ae volume := by
        have h2 := h0 (Metric.closedBall_mem_nhds 0 hε)
        refine mem_of_superset h2 fun s hs => ?_
        have hs' : h s ∈ Metric.closedBall 0 ε := hs
        rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs'
      obtain ⟨S1, hS1, S2, hS2, hS⟩ := mem_inf_iff.1 h1
      obtain ⟨δ, hδ, hδS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS1
      have hδ0 : 0 < δ := hδ
      have hm : 0 < min δ T := lt_min hδ0 hT
      let κ : ContDiffBump (min δ T / 2) :=
        ⟨min δ T / 8, min δ T / 4, by positivity, by linarith⟩
      have hκs : ∀ s, s ∉ Metric.closedBall (min δ T / 2) (min δ T / 4) →
          κ.normed volume s = 0 := by
        intro s hs
        have h2 : s ∉ Function.support (κ.normed volume) := by
          rw [κ.support_normed_eq]
          exact fun h3 => hs (Metric.ball_subset_closedBall h3)
        exact Function.notMem_support.1 h2
      have hball : Metric.closedBall (min δ T / 2) (min δ T / 4) ⊆ Ioo 0 (min δ T) := by
        rw [Real.closedBall_eq_Icc]
        intro s hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hκc : ContDiff ℝ ∞ (κ.normed volume) := κ.contDiff_normed
      have hκi : Integrable (κ.normed volume) volume := κ.integrable_normed
      have hζi : Integrable ζ volume := hζ.continuous.integrable_of_hasCompactSupport hζc
      obtain ⟨η, hη, hηc, hηT, hηd⟩ := exists_primitive (T := T)
        (φ := fun s => ζ s - (∫ r, ζ r) * κ.normed volume s) (hζ.sub (contDiff_const.mul hκc))
        (K := tsupport ζ ∪ Metric.closedBall (min δ T / 2) (min δ T / 4))
        (IsCompact.union hζc (isCompact_closedBall _ _))
        ⟨min δ T / 2, Or.inr (Metric.mem_closedBall_self (by positivity))⟩
        (union_subset hζT (hball.trans (Ioo_subset_Ioo_right (min_le_right _ _))))
        (fun s hs => by
          rw [mem_union, not_or] at hs
          change ζ s - (∫ r, ζ r) * κ.normed volume s = 0
          rw [image_eq_zero_of_notMem_tsupport hs.1, hκs s hs.2, mul_zero, sub_zero])
        (by rw [integral_sub hζi (hκi.const_mul _), integral_const_mul, κ.integral_normed, mul_one,
          sub_self])
      have h3 := hw η hη hηc hηT
      rw [hηd] at h3
      obtain ⟨Cζ, hCζ⟩ := hζc.exists_bound_of_continuous hζ.continuous
      obtain ⟨Cκ, hCκ⟩ := κ.hasCompactSupport_normed.exists_bound_of_continuous
        (hκc.continuous)
      have i1 : IntegrableOn (fun s => ζ s * h s) (Ioc 0 T) volume :=
        hi.bdd_mul (c := Cζ) hζ.continuous.aestronglyMeasurable (ae_of_all _ hCζ)
      have i2 : IntegrableOn (fun s => κ.normed volume s * h s) (Ioc 0 T) volume :=
        hi.bdd_mul (c := Cκ) hκc.continuous.aestronglyMeasurable (ae_of_all _ hCκ)
      have h4 : ∫ s in Ioc 0 T, (ζ s - (∫ r, ζ r) * κ.normed volume s) * h s
          = (∫ s in Ioc 0 T, ζ s * h s)
            - (∫ r, ζ r) * ∫ s in Ioc 0 T, κ.normed volume s * h s := by
        rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        change (ζ s - (∫ r, ζ r) * κ.normed volume s) * h s
          = ζ s * h s - (∫ r, ζ r) * (κ.normed volume s * h s)
        ring
      have h5 : ∫ s in Ioc 0 T, ζ s * h s
          = (∫ r, ζ r) * ∫ s in Ioc 0 T, κ.normed volume s * h s := by
        have h6 : ∫ s in Ioc 0 T, (ζ s - (∫ r, ζ r) * κ.normed volume s) * h s = 0 := h3
        linarith
      have h7 : |∫ s in Ioc 0 T, κ.normed volume s * h s| ≤ ε := by
        have h8 : ‖∫ s in Ioc 0 T, κ.normed volume s * h s‖
            ≤ ∫ s in Ioc 0 T, κ.normed volume s * ε := by
          refine norm_integral_le_of_norm_le (hκi.mul_const ε).integrableOn
            (ae_restrict_of_ae ?_)
          filter_upwards [hS2] with s hs
          rw [norm_mul, Real.norm_of_nonneg (κ.nonneg_normed s)]
          by_cases hsb : s ∈ Metric.closedBall (min δ T / 2) (min δ T / 4)
          · refine mul_le_mul_of_nonneg_left ?_ (κ.nonneg_normed s)
            have h9 := hball hsb
            have h10 : s ∈ {s | |h s| ≤ ε} := by
              rw [hS]
              exact ⟨hδS ⟨h9.1, h9.2.trans_le (min_le_left _ _)⟩, hs⟩
            exact h10
          · rw [hκs s hsb, zero_mul, zero_mul]
        refine h8.trans ((setIntegral_le_integral (hκi.mul_const ε)
          (ae_of_all _ fun s => mul_nonneg (κ.nonneg_normed s) hε.le)).trans ?_)
        rw [integral_mul_const, κ.integral_normed, one_mul]
      rw [h5, abs_mul]
      exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    by_contra hne
    have hpos : 0 < |∫ s in Ioc 0 T, ζ s * h s| := abs_pos.2 hne
    have hI : 0 ≤ |∫ s, ζ s| := abs_nonneg _
    have h1 := hle (|∫ s in Ioc 0 T, ζ s * h s| / (2 * (|∫ s, ζ s| + 1))) (by positivity)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h1
    nlinarith
  have h1 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo 0 T) (f := h)
    (μ := volume) ((hi.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn) fun ζ hζ hζc hζT => by
      rw [← key ζ hζ hζc hζT]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
      have h2 : s ∉ tsupport ζ := fun h3 => hs (Ioo_subset_Ioc_self (hζT h3))
      rw [image_eq_zero_of_notMem_tsupport h2, zero_smul]
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h2 : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, h2] with s hs hsT hsm
  exact hs ⟨hsm.1, lt_of_le_of_ne hsm.2 hsT⟩

end NestedVortices
