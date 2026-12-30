-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessConv
public import NestedVortices.MildWeights

/-!
# Mollifiers, the weight of the pressure estimate, and cutoffs
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Mollifiers -/

/-- The properties of a mollifier that the estimate needs. -/
structure IsMol (ρ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  even : ∀ x, ρ (-x) = ρ x
  nonneg : ∀ x, 0 ≤ ρ x
  integral_one : ∫ x, ρ x = 1
  supp : ∀ x, 1 / 4 < ‖x‖ → ρ x = 0

lemma isMol_mol (n : ℕ) : IsMol (mol n) where
  smooth := (molBump n).contDiff_normed
  compact := (molBump n).hasCompactSupport_normed
  even := fun x => (molBump n).normed_neg x
  nonneg := fun x => (molBump n).nonneg_normed x
  integral_one := (molBump n).integral_normed
  supp := fun x hx => by
    have h1 : x ∉ Function.support ((molBump n).normed (volume : Measure Plane)) := by
      rw [(molBump n).support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt]
      refine le_trans ?_ hx.le
      change 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4
      apply one_div_le_one_div_of_le (by norm_num)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact Function.notMem_support.1 h1

lemma integral_mol_sub {ρ : Plane → ℝ} (h : IsMol ρ) (x : Plane) : ∫ y, ρ (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun y => ρ y) volume x]
  exact h.integral_one

lemma integrable_mol_sub {ρ : Plane → ℝ} (h : IsMol ρ) (x : Plane) :
    Integrable (fun y => ρ (x - y)) volume := by
  have h1 := integrable_uconv h.smooth.continuous h.compact (f := fun _ => (1 : ℝ))
    continuous_const.locallyIntegrable x
  simpa using h1

lemma abs_uconv_le {ρ f : Plane → ℝ} {B : ℝ} (h : IsMol ρ) (hb : ∀ᵐ x, |f x| ≤ B) (x : Plane) :
    |uconv ρ f x| ≤ B := by
  have h1 : ‖∫ y, ρ (x - y) * f y‖ ≤ ∫ y, ρ (x - y) * B := by
    refine norm_integral_le_of_norm_le ((integrable_mol_sub h x).mul_const B)
      (hb.mono fun y hy => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h.nonneg _)]
    exact mul_le_mul_of_nonneg_left hy (h.nonneg _)
  rw [integral_mul_const, integral_mol_sub h, one_mul] at h1
  exact h1

lemma locallyIntegrable_sq {f : Plane → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x, |f x| ≤ B) : LocallyIntegrable (fun y => f y ^ 2) volume :=
  locallyIntegrable_of_bdd (B := B ^ 2) (hf.pow 2) (hb.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2)

/-- Jensen's inequality for the mollification. -/
lemma sq_uconv_le {ρ f : Plane → ℝ} {B : ℝ} (h : IsMol ρ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x, |f x| ≤ B) (x : Plane) :
    uconv ρ f x ^ 2 ≤ uconv ρ (fun y => f y ^ 2) x := by
  obtain ⟨m, hm⟩ : ∃ m, m = uconv ρ f x := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m, m = uconv ρ (fun y => f y ^ 2) x := ⟨_, rfl⟩
  have e1 : ∫ y, ρ (x - y) * f y = m := hm.symm
  have e2 : ∫ y, ρ (x - y) * f y ^ 2 = m2 := hm2.symm
  have hfi := integrable_uconv h.smooth.continuous h.compact (locallyIntegrable_of_bdd hf hb) x
  have hf2i := integrable_uconv h.smooth.continuous h.compact (locallyIntegrable_sq hf hb) x
  have h0 : 0 ≤ ∫ y, (ρ (x - y) * f y ^ 2 - 2 * m * (ρ (x - y) * f y) + m ^ 2 * ρ (x - y)) := by
    refine integral_nonneg fun y => ?_
    have h1 : ρ (x - y) * f y ^ 2 - 2 * m * (ρ (x - y) * f y) + m ^ 2 * ρ (x - y)
        = ρ (x - y) * (f y - m) ^ 2 := by ring
    change 0 ≤ ρ (x - y) * f y ^ 2 - 2 * m * (ρ (x - y) * f y) + m ^ 2 * ρ (x - y)
    rw [h1]
    exact mul_nonneg (h.nonneg _) (sq_nonneg _)
  have i1 : Integrable (fun y => ρ (x - y) * f y ^ 2 - 2 * m * (ρ (x - y) * f y)) volume :=
    hf2i.sub (hfi.const_mul (2 * m))
  have i2 : Integrable (fun y => m ^ 2 * ρ (x - y)) volume := (integrable_mol_sub h x).const_mul _
  rw [integral_add i1 i2, integral_sub hf2i (hfi.const_mul (2 * m)), integral_const_mul,
    integral_const_mul, integral_mol_sub h, e1, e2] at h0
  rw [← hm, ← hm2]
  nlinarith

lemma hasCompactSupport_sq {f : Plane → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport fun x => f x ^ 2 :=
  hc.comp_left (g := fun s : ℝ => s ^ 2) (by simp)

lemma integrable_sq_of_compact {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) volume :=
  (hf.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hc)

/-- The mollification does not increase the `L²` norm. -/
lemma integral_sq_uconv_le {ρ f : Plane → ℝ} (h : IsMol ρ) (hf : Continuous f)
    (hc : HasCompactSupport f) : ∫ x, uconv ρ f x ^ 2 ≤ ∫ x, f x ^ 2 := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf
  have hf2 : Continuous fun x => f x ^ 2 := hf.pow 2
  have hc2 := hasCompactSupport_sq hc
  have h1 : ∫ x, uconv ρ (fun y => f y ^ 2) x = ∫ x, f x ^ 2 := by
    have h2 := uconv_symm_of_even h.smooth.continuous h.compact h.even (f := fun _ => (1 : ℝ))
      continuous_const.locallyIntegrable hf2 hc2
    have h3 : ∀ x, uconv ρ (fun _ => (1 : ℝ)) x = 1 := fun x => by
      unfold uconv
      simp only [mul_one]
      exact integral_mol_sub h x
    simp only [h3, one_mul] at h2
    exact h2.symm
  rw [← h1]
  have c1 : Continuous (uconv ρ f) :=
    (contDiff_uconv h.smooth h.compact hf.locallyIntegrable).continuous
  have c2 : Continuous (uconv ρ fun y => f y ^ 2) :=
    (contDiff_uconv h.smooth h.compact hf2.locallyIntegrable).continuous
  exact integral_mono (integrable_sq_of_compact c1 (hasCompactSupport_uconv h.compact hc))
    (c2.integrable_of_hasCompactSupport (hasCompactSupport_uconv h.compact hc2))
    fun x => sq_uconv_le h hf.aestronglyMeasurable (ae_of_all _ hB) x

/-- The Cauchy--Schwarz inequality. -/
lemma abs_integral_mul_le_sqrt {f h : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    (hh : AEStronglyMeasurable h volume) (hf2 : Integrable (fun x => f x ^ 2) volume)
    (hh2 : Integrable (fun x => h x ^ 2) volume) :
    |∫ x, f x * h x| ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, h x ^ 2) := by
  have key : ∀ {u : Plane → ℝ}, AEStronglyMeasurable u volume →
      Integrable (fun x => u x ^ 2) volume →
      eLpNorm u 2 volume ≤ ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2)) := by
    intro u hu hi
    have e : (fun x => ‖u x‖ ^ 2) = fun x => u x ^ 2 :=
      funext fun x => by rw [Real.norm_eq_abs, sq_abs]
    refine eLpNorm_two_le hu (Real.sqrt_nonneg _) (by rw [e]; exact hi) ?_
    rw [e, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  exact abs_integral_mul_le_of_eLpNorm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (key hf hf2)
    (key hh hh2)

/-! ### The weight -/

/-- The decay `(1 + |x|)^{-3}`. -/
def decay (x : Plane) : ℝ := ((1 + ‖x‖) ^ 3)⁻¹

lemma decay_nonneg (x : Plane) : 0 ≤ decay x := by unfold decay; positivity

lemma continuous_decay : Continuous decay := by
  unfold decay
  exact (by fun_prop : Continuous fun x : Plane => (1 + ‖x‖) ^ 3).inv₀ fun x => by positivity

lemma integrable_decay : Integrable decay volume := by
  refine (mildWeight_integrable (p := 3) (by norm_num)).congr (ae_of_all _ fun x => ?_)
  change (1 + ‖x‖) ^ (-3 : ℝ) = ((1 + ‖x‖) ^ 3)⁻¹
  rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma decay_le_of_near {y ζ z : Plane} (h : ‖y - ζ‖ < 1 / 2) :
    decay (y - z) ≤ 8 * decay (ζ - z) := by
  have h1 : ‖ζ - z‖ ≤ ‖y - ζ‖ + ‖y - z‖ := by
    have := norm_sub_le (y - z) (y - ζ)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  have h2 : (1 + ‖ζ - z‖) ^ 3 ≤ 8 * (1 + ‖y - z‖) ^ 3 := by
    calc (1 + ‖ζ - z‖) ^ 3 ≤ (2 * (1 + ‖y - z‖)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (y - z)]) 3
      _ = 8 * (1 + ‖y - z‖) ^ 3 := by ring
  unfold decay
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The weighted energy is bounded by the supremum of the local energies. -/
lemma exists_weighted_energy : ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Plane) (e : Plane → ℝ) (B D : ℝ),
    AEStronglyMeasurable e volume → (∀ x, 0 ≤ e x) → (∀ᵐ x, e x ≤ B) →
    (∀ ζ, ∫ x in Metric.ball ζ (1 / 2), e x ≤ D) →
    Integrable (fun y => decay (y - z) * e y) volume ∧ ∫ y, decay (y - z) * e y ≤ K * D := by
  obtain ⟨I, hI⟩ : ∃ I : Plane → ℝ,
      I = (Metric.ball (0 : Plane) (1 / 2)).indicator fun _ => (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = volume.real (Metric.ball (0 : Plane) (1 / 2)) := ⟨_, rfl⟩
  have hv0 : 0 < v := by
    rw [hv]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hIi : Integrable I volume := by
    rw [hI, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have hIv : ∫ x, I x = v := by
    rw [hI, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, hv]
  have hI1 : ∀ x : Plane, ‖x‖ < 1 / 2 → I x = 1 := fun x hx => by
    rw [hI, Set.indicator_of_mem (by simpa using hx)]
  have hI0 : ∀ x : Plane, ¬‖x‖ < 1 / 2 → I x = 0 := fun x hx => by
    rw [hI, Set.indicator_of_notMem (by simpa using hx)]
  have hInn : ∀ x : Plane, 0 ≤ I x := fun x => by
    by_cases hx : ‖x‖ < 1 / 2
    · rw [hI1 x hx]; exact zero_le_one
    · rw [hI0 x hx]
  refine ⟨8 * (∫ x, decay x) / v, div_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg decay_nonneg)) hv0.le, fun z e B D he he0 heB hD => ?_⟩
  have hk : Integrable (fun ζ => decay (ζ - z)) volume := integrable_decay.comp_sub_right z
  have hke : Integrable (fun y => decay (y - z) * e y) volume := by
    refine (hk.bdd_mul (c := B) he (heB.mono fun y hy => ?_)).congr
      (ae_of_all _ fun y => mul_comm _ _)
    rwa [Real.norm_of_nonneg (he0 y)]
  refine ⟨hke, ?_⟩
  have hF := hk.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hIi
  have hF2 : Integrable (Function.uncurry fun y ζ => e y * (decay (ζ - z) * I (y - ζ)))
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
    refine hF.bdd_mul (c := B) (f := fun w : Plane × Plane => e w.1) he.comp_fst ?_
    have hB : ∀ᵐ y, ‖e y‖ ≤ B := heB.mono fun y hy => by rwa [Real.norm_of_nonneg (he0 y)]
    exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).ae hB
  have hlow : ∀ y, v / 8 * (decay (y - z) * e y) ≤
      ∫ ζ, e y * (decay (ζ - z) * I (y - ζ)) := by
    intro y
    have hIy : Integrable (fun ζ => I (y - ζ)) volume := hIi.comp_sub_left y
    have h1 : ∫ ζ, decay (y - z) / 8 * I (y - ζ) = decay (y - z) / 8 * v := by
      rw [integral_const_mul, integral_sub_left_eq_self I volume y, hIv]
    have h2 : decay (y - z) / 8 * v ≤ ∫ ζ, decay (ζ - z) * I (y - ζ) := by
      rw [← h1]
      refine integral_mono (hIy.const_mul _) (hIy.bdd_mul (c := 1)
        (continuous_decay.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun ζ => ?_)) fun ζ => ?_
      · rw [Real.norm_of_nonneg (decay_nonneg _)]
        unfold decay
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (ζ - z)]))
      · change decay (y - z) / 8 * I (y - ζ) ≤ decay (ζ - z) * I (y - ζ)
        by_cases h : ‖y - ζ‖ < 1 / 2
        · refine mul_le_mul_of_nonneg_right ?_ (hInn _)
          linarith [decay_le_of_near (z := z) h]
        · rw [hI0 _ h, mul_zero, mul_zero]
    rw [integral_const_mul]
    calc v / 8 * (decay (y - z) * e y) = e y * (decay (y - z) / 8 * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (he0 y)
  have hup : ∀ ζ, ∫ y, e y * (decay (ζ - z) * I (y - ζ)) ≤ decay (ζ - z) * D := by
    intro ζ
    have h1 : ∀ y, e y * (decay (ζ - z) * I (y - ζ))
        = decay (ζ - z) * (Metric.ball ζ (1 / 2)).indicator e y := by
      intro y
      by_cases h : ‖y - ζ‖ < 1 / 2
      · rw [hI1 _ h, Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm])]
        ring
      · rw [hI0 _ h, Set.indicator_of_notMem (by rwa [Metric.mem_ball, dist_eq_norm])]
        ring
    rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul,
      integral_indicator measurableSet_ball]
    exact mul_le_mul_of_nonneg_left (hD ζ) (decay_nonneg _)
  have h1 : ∫ y, v / 8 * (decay (y - z) * e y) ≤ ∫ ζ, decay (ζ - z) * D := by
    calc ∫ y, v / 8 * (decay (y - z) * e y)
        ≤ ∫ y, ∫ ζ, e y * (decay (ζ - z) * I (y - ζ)) :=
          integral_mono (hke.const_mul _) hF2.integral_prod_left hlow
      _ = ∫ ζ, ∫ y, e y * (decay (ζ - z) * I (y - ζ)) := integral_integral_swap hF2
      _ ≤ _ := integral_mono hF2.integral_prod_right (hk.mul_const D) hup
  rw [integral_const_mul, integral_mul_const, integral_sub_right_eq_self decay z] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hv0]
  linarith

/-- The weight of the pressure estimate: it is one on the disc of radius five. -/
def wgt (z y : Plane) : ℝ := min 1 (216 * decay (y - z))

lemma wgt_nonneg (z y : Plane) : 0 ≤ wgt z y :=
  le_min zero_le_one (mul_nonneg (by norm_num) (decay_nonneg _))

lemma wgt_le_one (z y : Plane) : wgt z y ≤ 1 := min_le_left _ _

lemma wgt_le (z y : Plane) : wgt z y ≤ 216 * decay (y - z) := min_le_right _ _

lemma wgt_eq_one {z y : Plane} (h : ‖y - z‖ ≤ 5) : wgt z y = 1 := by
  refine min_eq_left ?_
  unfold decay
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  calc (1 + ‖y - z‖) ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 216 := by norm_num

lemma wgt_tail {z y : Plane} (h : 4 ≤ ‖y - z‖) : ‖y - z‖⁻¹ ^ 3 ≤ wgt z y := by
  have h0 : 0 < ‖y - z‖ := by linarith
  refine le_min (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) ?_
  unfold decay
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (1 + ‖y - z‖) ^ 3 = (1 + ‖y - z‖) ^ 3 := one_mul _
    _ ≤ (6 * ‖y - z‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 216 * ‖y - z‖ ^ 3 := by ring

lemma continuous_wgt (z : Plane) : Continuous (wgt z) :=
  continuous_const.min (continuous_const.mul (continuous_decay.comp (by fun_prop)))

lemma integrable_wgt (z : Plane) : Integrable (wgt z) volume := by
  refine ((integrable_decay.comp_sub_right z).const_mul 216).mono'
    (continuous_wgt z).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (wgt_nonneg z y)]
  exact wgt_le z y

lemma integral_wgt_le (z : Plane) : ∫ y, wgt z y ≤ 216 * ∫ y, decay y := by
  rw [← integral_sub_right_eq_self decay z, ← integral_const_mul]
  exact integral_mono (integrable_wgt z) ((integrable_decay.comp_sub_right z).const_mul 216)
    fun y => wgt_le z y

/-! ### The cutoffs -/

/-- A cutoff that is one on the disc of radius two about `z`. -/
def eta (g : Cutoff) (z x : Plane) : ℝ := discCutoff g 2 (x - z)

lemma hasCompactSupport_of_disc {f : Plane → ℝ} {z : Plane} {r : ℝ}
    (h : ∀ x, r < ‖x - z‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall z r) fun x hx =>
    h x (by rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hx)

lemma contDiff_eta (g : Cutoff) (z : Plane) : ContDiff ℝ ∞ (eta g z) :=
  (contDiff_discCutoff g (by norm_num)).comp (contDiff_id.sub contDiff_const)

lemma eta_nonneg (g : Cutoff) (z x : Plane) : 0 ≤ eta g z x := discCutoff_nonneg g _ _

lemma eta_le_one (g : Cutoff) (z x : Plane) : eta g z x ≤ 1 := discCutoff_le_one g _ _

lemma eta_eq_one (g : Cutoff) {z x : Plane} (h : ‖x - z‖ ≤ 2) : eta g z x = 1 :=
  discCutoff_eq_one g (by norm_num) h

lemma eta_eq_zero (g : Cutoff) {z x : Plane} (h : 4 < ‖x - z‖) : eta g z x = 0 :=
  discCutoff_eq_zero g (by norm_num) (by linarith)

lemma hasCompactSupport_eta (g : Cutoff) (z : Plane) : HasCompactSupport (eta g z) :=
  hasCompactSupport_of_disc fun _ hx => eta_eq_zero g hx

/-- The square of the `L²` norm of the cutoff. -/
def etaMass (g : Cutoff) : ℝ := ∫ x, discCutoff g 2 x ^ 2

lemma etaMass_nonneg (g : Cutoff) : 0 ≤ etaMass g := integral_nonneg fun _ => sq_nonneg _

lemma integral_eta_sq (g : Cutoff) (z : Plane) : ∫ x, eta g z x ^ 2 = etaMass g :=
  integral_sub_right_eq_self (fun x => discCutoff g 2 x ^ 2) z

lemma integrable_eta_sq (g : Cutoff) (z : Plane) :
    Integrable (fun x => eta g z x ^ 2) volume :=
  integrable_sq_of_compact (contDiff_eta g z).continuous (hasCompactSupport_eta g z)

lemma contDiff_localCutoff (g : Cutoff) (z : Plane) : ContDiff ℝ ∞ (localCutoff g z) :=
  (contDiff_discCutoff g (by norm_num)).comp (contDiff_id.sub contDiff_const)

lemma localCutoff_eq_zero (g : Cutoff) {z x : Plane} (h : 3 / 2 < ‖x - z‖) :
    localCutoff g z x = 0 :=
  discCutoff_eq_zero g (by norm_num) (by linarith)

lemma hasCompactSupport_localCutoff (g : Cutoff) (z : Plane) :
    HasCompactSupport (localCutoff g z) :=
  hasCompactSupport_of_disc fun _ hx => localCutoff_eq_zero g hx

lemma localCutoff_nonneg (g : Cutoff) (z x : Plane) : 0 ≤ localCutoff g z x :=
  discCutoff_nonneg g _ _

lemma localCutoff_le_one (g : Cutoff) (z x : Plane) : localCutoff g z x ≤ 1 :=
  discCutoff_le_one g _ _

lemma exists_pd_localCutoff_le (g : Cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : Plane) (k : Fin 2) (x : Plane), |pd k (localCutoff g z) x| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_discCutoff_le g
  refine ⟨C / (3 / 4), by positivity, fun z k x => ?_⟩
  have h1 : pd k (localCutoff g z) x = fderiv ℝ (discCutoff g (3 / 4)) (x - z) (basisVec k) := by
    unfold pd
    have h2 : fderiv ℝ (localCutoff g z) x = fderiv ℝ (discCutoff g (3 / 4)) (x - z) :=
      fderiv_comp_sub (f := discCutoff g (3 / 4)) z
    rw [h2]
  rw [h1, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_basisVec, mul_one]
  exact hC _ (by norm_num) _

end NestedVortices
