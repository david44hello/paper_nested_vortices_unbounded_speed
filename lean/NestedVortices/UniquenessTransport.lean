-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessPair

/-!
# The transport term and the pressure term of the momentum pairing
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The commutator of the mollification with the multiplication by the velocity `a`. -/
def rem (ρ : Plane → ℝ) (a b : Plane → Plane) (k i : Fin 2) (x : Plane) : ℝ :=
  uconv ρ (fun y => a y k * dif a b i y) x - a x k * smd ρ a b i x

/-- The square of the local `L²` norm of the commutator. -/
def remMass (g : Cutoff) (z : Plane) (ρ : Plane → ℝ) (a b : Plane → Plane) (k i : Fin 2) : ℝ :=
  ∫ x, (eta g z x * rem ρ a b k i x) ^ 2

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
include h

lemma PairData.abs_coord_a_le (k : Fin 2) : ∀ᵐ x, |a x k| ≤ M :=
  h.aM.mono fun x hx => (norm_apply_le (a x) k).trans hx

lemma PairData.abs_mul_dif_le (k i : Fin 2) :
    ∀ᵐ x, |a x k * dif a b i x| ≤ M * (2 * M) := by
  filter_upwards [h.abs_coord_a_le k, h.difb i] with x h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) h.M_nonneg

lemma PairData.locallyIntegrable_mul_dif (k i : Fin 2) :
    LocallyIntegrable (fun x => a x k * dif a b i x) volume :=
  locallyIntegrable_of_bdd ((aestronglyMeasurable_coord h.am k).mul (h.difm i))
    (h.abs_mul_dif_le k i)

variable {ρ : Plane → ℝ} (hρ : IsMol ρ)
include hρ

lemma PairData.aestronglyMeasurable_rem (k i : Fin 2) :
    AEStronglyMeasurable (rem ρ a b k i) volume :=
  (contDiff_uconv hρ.smooth hρ.compact
    (h.locallyIntegrable_mul_dif k i)).continuous.aestronglyMeasurable.sub
    ((aestronglyMeasurable_coord h.am k).mul (h.contDiff_smd hρ i).continuous.aestronglyMeasurable)

lemma PairData.abs_rem_le (k i : Fin 2) : ∀ᵐ x, |rem ρ a b k i x| ≤ 4 * M ^ 2 := by
  filter_upwards [h.abs_coord_a_le k] with x hx
  have h1 := abs_uconv_le hρ (h.abs_mul_dif_le k i) x
  have h2 : |a x k * smd ρ a b i x| ≤ M * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hx (h.abs_smd_le hρ i x) (abs_nonneg _) h.M_nonneg
  unfold rem
  refine (abs_sub _ _).trans ?_
  linarith

lemma PairData.sq_eta_rem_le (g : Cutoff) (z : Plane) (k i : Fin 2) :
    ∀ᵐ x, ‖(eta g z x * rem ρ a b k i x) ^ 2‖ ≤ (4 * M ^ 2) ^ 2 * eta g z x ^ 2 := by
  filter_upwards [h.abs_rem_le hρ k i] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

lemma PairData.integrable_sq_eta_rem (g : Cutoff) (z : Plane) (k i : Fin 2) :
    Integrable (fun x => (eta g z x * rem ρ a b k i x) ^ 2) volume :=
  ((integrable_eta_sq g z).const_mul _).mono'
    (((contDiff_eta g z).continuous.aestronglyMeasurable.mul
      (h.aestronglyMeasurable_rem hρ k i)).pow 2) (h.sq_eta_rem_le hρ g z k i)

lemma PairData.remMass_le (g : Cutoff) (z : Plane) (k i : Fin 2) :
    remMass g z ρ a b k i ≤ (4 * M ^ 2) ^ 2 * etaMass g := by
  rw [← integral_eta_sq g z, ← integral_const_mul]
  refine integral_mono_ae (h.integrable_sq_eta_rem hρ g z k i)
    ((integrable_eta_sq g z).const_mul _) ?_
  filter_upwards [h.sq_eta_rem_le hρ g z k i] with x hx
  exact (le_abs_self _).trans hx

end

/-! ### The commutator vanishes in the limit -/

lemma ae_tendsto_uconv_mol {f : Plane → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, Tendsto (fun n => uconv (mol n) f x) atTop (𝓝 (f x)) := by
  have h1 : Tendsto (fun n => (molBump n).rOut) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    change 1 / 4 * (1 / ((n : ℝ) + 1)) = 1 / (4 * ((n : ℝ) + 1))
    rw [one_div_mul_one_div]
  have h2 : ∀ᶠ n in atTop, (molBump n).rOut ≤ 2 * (molBump n).rIn := by
    refine Eventually.of_forall fun n => ?_
    change 1 / (4 * ((n : ℝ) + 1)) ≤ 2 * (1 / (8 * ((n : ℝ) + 1)))
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_of_eq ?_
    field_simp
    norm_num
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h1 h2 hf]
    with x hx
  refine hx.congr fun n => ?_
  rw [convolution_eq_swap]
  rfl

lemma PairData.tendsto_remMass {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
    (g : Cutoff) (z : Plane) (k i : Fin 2) :
    Tendsto (fun n => remMass g z (mol n) a b k i) atTop (𝓝 0) := by
  have h1 := ae_tendsto_uconv_mol (h.locallyIntegrable_mul_dif k i)
  have h2 := ae_tendsto_uconv_mol (h.difl i)
  have h3 := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Plane))
    (F := fun n x => (eta g z x * rem (mol n) a b k i x) ^ 2) (f := fun _ => 0)
    (fun x => (4 * M ^ 2) ^ 2 * eta g z x ^ 2)
    (fun n => (h.integrable_sq_eta_rem (isMol_mol n) g z k i).aestronglyMeasurable)
    ((integrable_eta_sq g z).const_mul _) (fun n => h.sq_eta_rem_le (isMol_mol n) g z k i) (by
      filter_upwards [h1, h2] with x hx1 hx2
      have h4 : Tendsto (fun n => rem (mol n) a b k i x) atTop
          (𝓝 (a x k * dif a b i x - a x k * dif a b i x)) := hx1.sub (hx2.const_mul (a x k))
      have h5 := (h4.const_mul (eta g z x)).pow 2
      rwa [sub_self, mul_zero, zero_pow two_ne_zero] at h5)
  rwa [integral_zero] at h3

/-! ### The quadratic term -/

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
include h

/-- The part with the smooth velocity. -/
lemma PairData.transport_b {z : Plane} {Φ : Plane → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hs : ∀ x, 2 < ‖x - z‖ → Φ x = 0) (hE : ∫ x, Φ x ^ 2 ≤ wen z a b) (i : Fin 2) :
    |(∫ x, dif a b 0 x * (b x i * pd 0 Φ x)) + ∫ x, dif a b 1 x * (b x i * pd 1 Φ x)|
      ≤ 2 * M * wen z a b := by
  have hc : HasCompactSupport Φ := hasCompactSupport_of_disc hs
  have hbi := contDiff_coord h.bs i
  have h0 := h.dif_div (hbi.mul hΦ) (hc.mul_left (f := fun x => b x i))
  have hN : ∀ k : Fin 2, |∫ x, dif a b k x * (pd k (fun y => b y i) x * Φ x)|
      ≤ M * wen z a b := by
    intro k
    have hB : ∀ x, |pd k (fun y => b y i) x| ≤ M := by
      intro x
      have h1 : pd k (fun y => b y i) x = fderiv ℝ b x (basisVec k) i :=
        (fderiv_apply_coord (h.bs.differentiable (by simp) x) (basisVec k) i).symm
      rw [h1]
      refine (norm_apply_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [norm_basisVec, mul_one]
      exact (h.bM x).2
    have hM := h.M_nonneg
    have i1 := (h.integrable_wgt_dif z k).add (integrable_sq_of_compact hΦ.continuous hc)
    have h1 : ‖∫ x, dif a b k x * (pd k (fun y => b y i) x * Φ x)‖
        ≤ ∫ x, M / 2 * (wgt z x * dif a b k x ^ 2 + Φ x ^ 2) := by
      refine norm_integral_le_of_norm_le (i1.const_mul (M / 2)) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases hx : 2 < ‖x - z‖
      · rw [hs x hx, abs_zero, mul_zero, mul_zero]
        exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (wgt_nonneg z x) (sq_nonneg _))
          (sq_nonneg _))
      · rw [wgt_eq_one (by linarith [not_lt.1 hx]), one_mul]
        have h2 : |pd k (fun y => b y i) x| * |Φ x| ≤ M * |Φ x| :=
          mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (dif a b k x))
        have h4 : |dif a b k x| * |Φ x| ≤ (dif a b k x ^ 2 + Φ x ^ 2) / 2 := by
          nlinarith [sq_nonneg (|dif a b k x| - |Φ x|), sq_abs (dif a b k x), sq_abs (Φ x)]
        calc _ ≤ |dif a b k x| * (M * |Φ x|) := h3
          _ = M * (|dif a b k x| * |Φ x|) := by ring
          _ ≤ M * ((dif a b k x ^ 2 + Φ x ^ 2) / 2) := mul_le_mul_of_nonneg_left h4 hM
          _ = _ := by ring
    rw [integral_const_mul,
      integral_add (h.integrable_wgt_dif z k) (integrable_sq_of_compact hΦ.continuous hc)] at h1
    refine h1.trans ?_
    have h5 := h.integral_wgt_dif_le z k
    calc M / 2 * ((∫ x, wgt z x * dif a b k x ^ 2) + ∫ x, Φ x ^ 2)
        ≤ M / 2 * (wen z a b + wen z a b) :=
          mul_le_mul_of_nonneg_left (add_le_add h5 hE) (by linarith)
      _ = M * wen z a b := by ring
  have hsplit : ∀ k : Fin 2, ∫ x, dif a b k x * pd k (fun y => b y i * Φ y) x
      = (∫ x, dif a b k x * (b x i * pd k Φ x))
        + ∫ x, dif a b k x * (pd k (fun y => b y i) x * Φ x) := by
    intro k
    have i1 : Integrable (fun x => dif a b k x * (b x i * pd k Φ x)) volume :=
      integrable_mul_test (h.difl k) (hbi.continuous.mul (contDiff_pd hΦ k).continuous)
        (hasCompactSupport_pd hc k).mul_left
    have i2 : Integrable (fun x => dif a b k x * (pd k (fun y => b y i) x * Φ x)) volume :=
      integrable_mul_test (h.difl k) ((contDiff_pd hbi k).continuous.mul hΦ.continuous)
        hc.mul_left
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change dif a b k x * pd k (fun y => b y i * Φ y) x
      = dif a b k x * (b x i * pd k Φ x) + dif a b k x * (pd k (fun y => b y i) x * Φ x)
    rw [pd_mul hbi hΦ]
    ring
  have h0' : (∫ x, dif a b 0 x * pd 0 (fun y => b y i * Φ y) x)
      + ∫ x, dif a b 1 x * pd 1 (fun y => b y i * Φ y) x = 0 := h0
  rw [hsplit, hsplit] at h0'
  have h1 := abs_le.1 (hN 0)
  have h2 := abs_le.1 (hN 1)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable {ρ : Plane → ℝ} (hρ : IsMol ρ)
include hρ

/-- The main part with the bounded velocity: the transport of the energy density. -/
lemma PairData.transport_main (g : Cutoff) (z : Plane) {K : ℝ}
    (hK : ∀ (k : Fin 2) (x : Plane), |pd k (localCutoff g z) x| ≤ K) (i : Fin 2) :
    |(∫ x, a x 0 * (smd ρ a b i x * pd 0 (locF ρ (localCutoff g z) a b i) x))
        + ∫ x, a x 1 * (smd ρ a b i x * pd 1 (locF ρ (localCutoff g z) a b i) x)|
      ≤ M * K * wen z a b := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hs := h.contDiff_smd hρ i
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have hψ : ContDiff ℝ ∞ fun x => localCutoff g z x * (smd ρ a b i x * smd ρ a b i x) :=
    hθ.mul (hs.mul hs)
  have hψc : HasCompactSupport fun x => localCutoff g z x * (smd ρ a b i x * smd ρ a b i x) :=
    hθc.mul_right
  have h0 := weakdiv_coord h.al h.adiv hψ hψc
  have i1 : ∀ k : Fin 2, Integrable (fun x => a x k *
      pd k (fun x => localCutoff g z x * (smd ρ a b i x * smd ρ a b i x)) x) volume := fun k =>
    integrable_mul_test (h.al k) (contDiff_pd hψ k).continuous (hasCompactSupport_pd hψc k)
  have i2 : ∀ k : Fin 2, Integrable (fun x => a x k *
      (pd k (localCutoff g z) x * smd ρ a b i x ^ 2)) volume := fun k =>
    integrable_mul_test (h.al k)
      ((contDiff_pd hθ k).continuous.mul (hs.continuous.pow 2))
      (hasCompactSupport_pd hθc k).mul_right
  have hsplit : ∀ k : Fin 2,
      ∫ x, a x k * (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x)
      = 1 / 2 * (∫ x, a x k *
          pd k (fun x => localCutoff g z x * (smd ρ a b i x * smd ρ a b i x)) x)
        + 1 / 2 * ∫ x, a x k * (pd k (localCutoff g z) x * smd ρ a b i x ^ 2) := by
    intro k
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i1 k).const_mul (1 / 2)) ((i2 k).const_mul (1 / 2))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change a x k * (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x)
      = 1 / 2 * (a x k * pd k (fun x => localCutoff g z x * (smd ρ a b i x * smd ρ a b i x)) x)
        + 1 / 2 * (a x k * (pd k (localCutoff g z) x * smd ρ a b i x ^ 2))
    rw [h.pd_locF hρ hθ, pd_mul hθ (hs.mul hs), pd_mul hs hs]
    ring
  have hB : ∀ k : Fin 2, |∫ x, a x k * (pd k (localCutoff g z) x * smd ρ a b i x ^ 2)|
      ≤ M * K * wen z a b := by
    intro k
    have h1 : ‖∫ x, a x k * (pd k (localCutoff g z) x * smd ρ a b i x ^ 2)‖
        ≤ ∫ x, M * K * (eta g z x * smd ρ a b i x ^ 2) := by
      refine norm_integral_le_of_norm_le ((h.integrable_eta_smd hρ g z i).const_mul _) ?_
      filter_upwards [h.abs_coord_a_le k] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (smd ρ a b i x))]
      have h2 : |pd k (localCutoff g z) x| ≤ K * eta g z x := by
        by_cases hx2 : 3 / 2 < ‖x - z‖
        · rw [pd_eq_zero (fun y hy => localCutoff_eq_zero g hy) k hx2, abs_zero]
          exact mul_nonneg hK0 (eta_nonneg g z x)
        · rw [eta_eq_one g (by linarith [not_lt.1 hx2]), mul_one]
          exact hK k x
      calc |a x k| * (|pd k (localCutoff g z) x| * smd ρ a b i x ^ 2)
          ≤ M * (K * eta g z x * smd ρ a b i x ^ 2) :=
            mul_le_mul hx (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
              (mul_nonneg (abs_nonneg _) (sq_nonneg _)) h.M_nonneg
        _ = _ := by ring
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h.integral_eta_smd_le hρ g z i)
      (mul_nonneg h.M_nonneg hK0))
  rw [hsplit, hsplit]
  have h1 := abs_le.1 (hB 0)
  have h2 := abs_le.1 (hB 1)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The commutator part. -/
lemma PairData.transport_rem (g : Cutoff) (z : Plane) {G : ℝ} {k i : Fin 2}
    (hG : ∫ x, pd k (locF ρ (localCutoff g z) a b i) x ^ 2 ≤ G) :
    |∫ x, rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x|
      ≤ Real.sqrt (remMass g z ρ a b k i) * Real.sqrt G := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hF := contDiff_pd (h.contDiff_locF hρ hθ i) k
  have hFc := hasCompactSupport_pd (hasCompactSupport_locF (ρ := ρ) (a := a) (b := b) hθc i) k
  have h1 : ∫ x, rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x
      = ∫ x, eta g z x * rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x
      = eta g z x * rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x
    by_cases hx : 3 / 2 < ‖x - z‖
    · have h2 : pd k (locF ρ (localCutoff g z) a b i) x = 0 := by
        refine pd_eq_zero (z := z) (r := 3 / 2) (fun y hy => ?_) k hx
        change localCutoff g z y * _ = 0
        rw [localCutoff_eq_zero g hy, zero_mul]
      rw [h2, mul_zero, mul_zero]
    · rw [eta_eq_one g (by linarith [not_lt.1 hx]), one_mul]
  rw [h1]
  refine (abs_integral_mul_le_sqrt ((contDiff_eta g z).continuous.aestronglyMeasurable.mul
    (h.aestronglyMeasurable_rem hρ k i)) hF.continuous.aestronglyMeasurable
    (h.integrable_sq_eta_rem hρ g z k i)
    (integrable_sq_of_compact hF.continuous hFc)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _)

/-- The part with the bounded velocity. -/
lemma PairData.transport_a (g : Cutoff) (z : Plane) {K G : ℝ}
    (hK : ∀ (k : Fin 2) (x : Plane), |pd k (localCutoff g z) x| ≤ K) (i : Fin 2)
    (hG : ∀ k : Fin 2, ∫ x, pd k (locF ρ (localCutoff g z) a b i) x ^ 2 ≤ G) :
    |(∫ x, a x 0 * dif a b i x * pd 0 (uconv ρ (locF ρ (localCutoff g z) a b i)) x)
        + ∫ x, a x 1 * dif a b i x * pd 1 (uconv ρ (locF ρ (localCutoff g z) a b i)) x|
      ≤ M * K * wen z a b + (Real.sqrt (remMass g z ρ a b 0 i) * Real.sqrt G
        + Real.sqrt (remMass g z ρ a b 1 i) * Real.sqrt G) := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hF := h.contDiff_locF hρ hθ i
  have hFc := hasCompactSupport_locF (ρ := ρ) (a := a) (b := b) hθc i
  have hsplit : ∀ k : Fin 2,
      ∫ x, a x k * dif a b i x * pd k (uconv ρ (locF ρ (localCutoff g z) a b i)) x
      = (∫ x, a x k * (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x))
        + ∫ x, rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x := by
    intro k
    have hP := (contDiff_pd hF k).continuous
    have hPc := hasCompactSupport_pd hFc k
    have hl := h.locallyIntegrable_mul_dif k i
    have h1 : pd k (uconv ρ (locF ρ (localCutoff g z) a b i))
        = uconv ρ (pd k (locF ρ (localCutoff g z) a b i)) :=
      funext fun x => pd_uconv_right hρ.smooth.continuous hF hFc k x
    rw [h1, ← uconv_symm_of_even hρ.smooth.continuous hρ.compact hρ.even hl hP hPc]
    have i1 : Integrable (fun x => uconv ρ (fun y => a y k * dif a b i y) x
        * pd k (locF ρ (localCutoff g z) a b i) x) volume :=
      ((contDiff_uconv hρ.smooth hρ.compact hl).continuous.mul hP
        ).integrable_of_hasCompactSupport hPc.mul_left
    have i2 : Integrable (fun x => a x k *
        (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x)) volume :=
      integrable_mul_test (h.al k) ((h.contDiff_smd hρ i).continuous.mul hP) hPc.mul_left
    have h2 : ∫ x, rem ρ a b k i x * pd k (locF ρ (localCutoff g z) a b i) x
        = (∫ x, uconv ρ (fun y => a y k * dif a b i y) x
            * pd k (locF ρ (localCutoff g z) a b i) x)
          - ∫ x, a x k * (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x) := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (uconv ρ (fun y => a y k * dif a b i y) x - a x k * smd ρ a b i x)
          * pd k (locF ρ (localCutoff g z) a b i) x
        = uconv ρ (fun y => a y k * dif a b i y) x * pd k (locF ρ (localCutoff g z) a b i) x
          - a x k * (smd ρ a b i x * pd k (locF ρ (localCutoff g z) a b i) x)
      ring
    rw [h2]
    ring
  rw [hsplit, hsplit]
  have h1 := abs_le.1 (h.transport_main hρ g z hK i)
  have h2 := abs_le.1 (h.transport_rem hρ g z (hG 0))
  have h3 := abs_le.1 (h.transport_rem hρ g z (hG 1))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The pressure term -/

lemma PairData.pressure_le (g : Cutoff) (z : Plane) {K C : ℝ}
    (hK : ∀ (k : Fin 2) (x : Plane), |pd k (localCutoff g z) x| ≤ K) (hC : 0 < C)
    {p q : Plane → ℝ} (hp : IsCanonicalPressure a p) (hq : IsCanonicalPressure b q)
    (hctrl : PressureControl C M a b) :
    |(∫ x, p x * (pd 0 (uconv ρ (locF ρ (localCutoff g z) a b 0)) x
          + pd 1 (uconv ρ (locF ρ (localCutoff g z) a b 1)) x))
        - ∫ x, q x * (pd 0 (uconv ρ (locF ρ (localCutoff g z) a b 0)) x
          + pd 1 (uconv ρ (locF ρ (localCutoff g z) a b 1)) x)|
      ≤ 4 * (M * (1 + C * (4 * K ^ 2)
        + C ^ 2 * (4 * K ^ 2) * etaMass g * (216 * ∫ y, decay y))) * wen z a b := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hF := fun i => h.contDiff_locF hρ hθ i
  have hFc := fun i => hasCompactSupport_locF (ρ := ρ) (a := a) (b := b) hθc i
  have hΦ := fun i => contDiff_uconv hρ.smooth hρ.compact (hF i).continuous.locallyIntegrable
  have hΦc := fun i => hasCompactSupport_uconv hρ.compact (hFc i)
  obtain ⟨S, hS⟩ : ∃ S : Plane → ℝ, S = fun x => pd 0 (localCutoff g z) x * smd ρ a b 0 x
    + pd 1 (localCutoff g z) x * smd ρ a b 1 x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Plane → ℝ, f = fun x =>
    pd 0 (uconv ρ (locF ρ (localCutoff g z) a b 0)) x
      + pd 1 (uconv ρ (locF ρ (localCutoff g z) a b 1)) x := ⟨_, rfl⟩
  have hSc : Continuous S := by
    rw [hS]
    exact ((contDiff_pd hθ 0).continuous.mul (h.contDiff_smd hρ 0).continuous).add
      ((contDiff_pd hθ 1).continuous.mul (h.contDiff_smd hρ 1).continuous)
  have hS0 : ∀ x, 3 / 2 < ‖x - z‖ → S x = 0 := by
    intro x hx
    rw [hS]
    change pd 0 (localCutoff g z) x * _ + pd 1 (localCutoff g z) x * _ = 0
    rw [pd_eq_zero (fun y hy => localCutoff_eq_zero g hy) 0 hx,
      pd_eq_zero (fun y hy => localCutoff_eq_zero g hy) 1 hx, zero_mul, zero_mul, add_zero]
  have hScs : HasCompactSupport S := hasCompactSupport_of_disc hS0
  have hfS : f = uconv ρ S := by
    funext x
    rw [hf]
    change pd 0 (uconv ρ (locF ρ (localCutoff g z) a b 0)) x
      + pd 1 (uconv ρ (locF ρ (localCutoff g z) a b 1)) x = uconv ρ S x
    rw [pd_uconv_right hρ.smooth.continuous (hF 0) (hFc 0),
      pd_uconv_right hρ.smooth.continuous (hF 1) (hFc 1),
      ← uconv_add hρ.smooth.continuous hρ.compact
        (contDiff_pd (hF 0) 0).continuous.locallyIntegrable
        (contDiff_pd (hF 1) 1).continuous.locallyIntegrable]
    refine uconv_congr_ae ρ (ae_of_all _ fun y => ?_) x
    change pd 0 (locF ρ (localCutoff g z) a b 0) y + pd 1 (locF ρ (localCutoff g z) a b 1) y = S y
    rw [h.pd_locF hρ hθ, h.pd_locF hρ hθ, hS]
    linear_combination localCutoff g z y * h.div_smd hρ y
  have hfs : ContDiff ℝ ∞ f := by
    rw [hfS]
    exact contDiff_uconv hρ.smooth hρ.compact hSc.locallyIntegrable
  have hf0 : ∀ x, 2 < ‖x - z‖ → f x = 0 := by
    intro x hx
    rw [hfS]
    exact uconv_eq_zero hρ.supp hS0 (by linarith)
  have hfc : HasCompactSupport f := hasCompactSupport_of_disc hf0
  have hfi : ∫ x, f x = 0 := by
    rw [hf, integral_add ((contDiff_pd (hΦ 0) 0).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hΦc 0) 0)) ((contDiff_pd (hΦ 1)
      1).continuous.integrable_of_hasCompactSupport (hasCompactSupport_pd (hΦc 1) 1)),
      integral_pd_eq_zero (hΦ 0) (hΦc 0), integral_pd_eq_zero (hΦ 1) (hΦc 1), add_zero]
  have hE0 := h.wen_nonneg z
  have hf2 : ∫ x, f x ^ 2 ≤ 4 * K ^ 2 * wen z a b := by
    have h1 : ∫ x, f x ^ 2 ≤ ∫ x, S x ^ 2 := by
      rw [hfS]
      exact integral_sq_uconv_le hρ hSc hScs
    have i0 := h.integrable_eta_smd hρ g z 0
    have i1 := h.integrable_eta_smd hρ g z 1
    have h2 : ∫ x, S x ^ 2 ≤ ∫ x, 2 * K ^ 2 * (eta g z x * smd ρ a b 0 x ^ 2
        + eta g z x * smd ρ a b 1 x ^ 2) := by
      refine integral_mono (integrable_sq_of_compact hSc hScs)
        ((i0.add i1).const_mul _) fun x => ?_
      change S x ^ 2 ≤ 2 * K ^ 2 * (eta g z x * smd ρ a b 0 x ^ 2 + eta g z x * smd ρ a b 1 x ^ 2)
      by_cases hx : 3 / 2 < ‖x - z‖
      · rw [hS0 x hx, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (eta_nonneg g z x) (sq_nonneg _))
          (mul_nonneg (eta_nonneg g z x) (sq_nonneg _)))
      · rw [eta_eq_one g (by linarith [not_lt.1 hx]), one_mul, one_mul, hS]
        change (pd 0 (localCutoff g z) x * smd ρ a b 0 x
          + pd 1 (localCutoff g z) x * smd ρ a b 1 x) ^ 2 ≤ _
        have h3 : ∀ k i : Fin 2, (pd k (localCutoff g z) x * smd ρ a b i x) ^ 2
            ≤ K ^ 2 * smd ρ a b i x ^ 2 := by
          intro k i
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK k x) 2
        have h4 := add_sq_le (a := pd 0 (localCutoff g z) x * smd ρ a b 0 x)
          (b := pd 1 (localCutoff g z) x * smd ρ a b 1 x)
        linarith [h3 0 0, h3 1 1]
    rw [integral_const_mul, integral_add i0 i1] at h2
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (h.integral_eta_smd_le hρ g z 0)
      (h.integral_eta_smd_le hρ g z 1)) (show (0 : ℝ) ≤ 2 * K ^ 2 by positivity)
    linarith
  have hf1 : (∫ x, |f x|) ^ 2 ≤ 4 * K ^ 2 * wen z a b * etaMass g := by
    have h1 : ∫ x, |f x| = ∫ x, |f x| * eta g z x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change |f x| = |f x| * eta g z x
      by_cases hx : 2 < ‖x - z‖
      · rw [hf0 x hx, abs_zero, zero_mul]
      · rw [eta_eq_one g (not_lt.1 hx), mul_one]
    have e1 : (fun x => |f x| ^ 2) = fun x => f x ^ 2 := funext fun x => sq_abs _
    have h2 := abs_integral_mul_le_sqrt (f := fun x => |f x|) (h := eta g z)
      hfs.continuous.abs.aestronglyMeasurable (contDiff_eta g z).continuous.aestronglyMeasurable
      (by rw [e1]; exact integrable_sq_of_compact hfs.continuous hfc) (integrable_eta_sq g z)
    rw [← h1, integral_eta_sq] at h2
    simp only [sq_abs] at h2
    have h0 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc (∫ x, |f x|) ^ 2 = abs (∫ x, |f x|) ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (etaMass g)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = (∫ x, f x ^ 2) * etaMass g := by
          rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (etaMass_nonneg g)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hf2 (etaMass_nonneg g)
  have hmain := hctrl p q hp hq z f (wgt z) hfs hfc hf0 hfi (integrable_wgt z) (wgt_nonneg z)
    (wgt_le_one z) (fun x hx => (wgt_eq_one (by linarith)).ge) (fun x hx => wgt_tail hx)
  have hdec : 0 ≤ ∫ y, decay y := integral_nonneg decay_nonneg
  have hw0 : 0 ≤ ∫ y, wgt z y := integral_nonneg (wgt_nonneg z)
  have h6 : C * ∫ x, f x ^ 2 ≤ C * (4 * K ^ 2 * wen z a b) := mul_le_mul_of_nonneg_left hf2 hC.le
  have h7 : (C * ∫ x, |f x|) ^ 2 * ∫ y, wgt z y
      ≤ C ^ 2 * (4 * K ^ 2 * wen z a b * etaMass g) * (216 * ∫ y, decay y) := by
    rw [mul_pow]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hf1 (sq_nonneg _)) (integral_wgt_le z) hw0 ?_
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hE0)
      (etaMass_nonneg g))
  have h8 : 4 * (M * ((∫ x, wgt z x * ‖a x - b x‖ ^ 2) + C * (∫ x, f x ^ 2)
      + (C * ∫ x, |f x|) ^ 2 * ∫ x, wgt z x))
      ≤ 4 * (M * (wen z a b + C * (4 * K ^ 2 * wen z a b)
        + C ^ 2 * (4 * K ^ 2 * wen z a b * etaMass g) * (216 * ∫ y, decay y))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl h6) h7) h.M_nonneg) (by norm_num)
  rw [hf] at hmain
  refine hmain.trans ?_
  rw [hf] at h8
  refine h8.trans (le_of_eq ?_)
  ring

end

end NestedVortices
