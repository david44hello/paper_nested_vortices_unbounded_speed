-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessWeight

/-!
# The mollified difference of two velocities: divergence, vorticity, gradient and energy
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The hypotheses on a bounded velocity `a` with bounded vorticity and a smooth velocity `b`. -/
structure PairData (M W : ℝ) (a b : Plane → Plane) : Prop where
  am : AEStronglyMeasurable a volume
  bs : ContDiff ℝ ∞ b
  aM : ∀ᵐ x, ‖a x‖ ≤ M
  bM : ∀ x, ‖b x‖ ≤ M ∧ ‖fderiv ℝ b x‖ ≤ M
  adiv : WeaklyDivergenceFree a
  bdiv : ∀ x, divergence b x = 0
  vort : ∃ w, HasWeakVorticity a w ∧ ∀ᵐ x, |w x| ≤ W

/-- The components of the difference. -/
def dif (a b : Plane → Plane) (i : Fin 2) (x : Plane) : ℝ := a x i - b x i

/-- The components of the mollified difference. -/
def smd (ρ : Plane → ℝ) (a b : Plane → Plane) (i : Fin 2) : Plane → ℝ := uconv ρ (dif a b i)

/-- The localized mollified difference. -/
def locF (ρ θ : Plane → ℝ) (a b : Plane → Plane) (i : Fin 2) (x : Plane) : ℝ :=
  θ x * smd ρ a b i x

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
include h

lemma PairData.bm : AEStronglyMeasurable b volume := h.bs.continuous.aestronglyMeasurable

lemma PairData.bMae : ∀ᵐ x, ‖b x‖ ≤ M := ae_of_all _ fun x => (h.bM x).1

lemma PairData.M_nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bM 0).1

lemma PairData.difm (i : Fin 2) : AEStronglyMeasurable (dif a b i) volume :=
  (aestronglyMeasurable_coord h.am i).sub (aestronglyMeasurable_coord h.bm i)

lemma PairData.difb (i : Fin 2) : ∀ᵐ x, |dif a b i x| ≤ 2 * M := by
  filter_upwards [h.aM] with x hx
  unfold dif
  refine (abs_sub _ _).trans ?_
  linarith [(norm_apply_le (a x) i).trans hx, (norm_apply_le (b x) i).trans (h.bM x).1]

lemma PairData.difl (i : Fin 2) : LocallyIntegrable (dif a b i) volume :=
  locallyIntegrable_of_bdd (h.difm i) (h.difb i)

lemma PairData.al (i : Fin 2) : LocallyIntegrable (fun x => a x i) volume :=
  locallyIntegrable_coord (locallyIntegrable_of_bdd h.am h.aM) i

lemma PairData.bl (i : Fin 2) : LocallyIntegrable (fun x => b x i) volume :=
  (contDiff_coord h.bs i).continuous.locallyIntegrable

end

lemma weakdiv_coord {v : Plane → Plane}
    (hl : ∀ i : Fin 2, LocallyIntegrable (fun x => v x i) volume)
    (hv : WeaklyDivergenceFree v) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, v x 0 * pd 0 φ x) + ∫ x, v x 1 * pd 1 φ x = 0 := by
  have hi : ∀ i : Fin 2, Integrable (fun x => v x i * pd i φ x) volume := fun i =>
    integrable_mul_test (hl i) (contDiff_pd hφ i).continuous (hasCompactSupport_pd hc i)
  rw [← integral_add (hi 0) (hi 1), ← hv φ hφ hc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (fderiv_eq_pd φ x (v x)).symm

lemma PairData.dif_div {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, dif a b 0 x * pd 0 φ x) + ∫ x, dif a b 1 x * pd 1 φ x = 0 := by
  have h1 := weakdiv_coord h.al h.adiv hφ hc
  have h2 := weakdiv_coord h.bl (weaklyDivergenceFree_of_smooth h.bs h.bdiv) hφ hc
  have h3 : ∀ i : Fin 2, ∫ x, dif a b i x * pd i φ x
      = (∫ x, a x i * pd i φ x) - ∫ x, b x i * pd i φ x := by
    intro i
    rw [← integral_sub (integrable_mul_test (h.al i) (contDiff_pd hφ i).continuous
      (hasCompactSupport_pd hc i)) (integrable_mul_test (h.bl i) (contDiff_pd hφ i).continuous
      (hasCompactSupport_pd hc i))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (a x i - b x i) * pd i φ x = a x i * pd i φ x - b x i * pd i φ x
    ring
  rw [h3, h3]
  linarith

lemma contDiff_translate {ρ : Plane → ℝ} (hρ : IsMol ρ) (x : Plane) :
    ContDiff ℝ ∞ fun y => ρ (x - y) := hρ.smooth.comp (contDiff_const.sub contDiff_id)

lemma hasCompactSupport_translate {ρ : Plane → ℝ} (hρ : IsMol ρ) (x : Plane) :
    HasCompactSupport fun y => ρ (x - y) := hρ.compact.comp_homeomorph (Homeomorph.subLeft x)

lemma abs_curl_uconv_le {ρ : Plane → ℝ} (hρ : IsMol ρ) {v : Plane → Plane} {w : Plane → ℝ} {B : ℝ}
    (hl : ∀ i : Fin 2, LocallyIntegrable (fun x => v x i) volume) (hw : HasWeakVorticity v w)
    (hB : ∀ᵐ x, |w x| ≤ B) (x : Plane) :
    |uconv (pd 0 ρ) (fun y => v y 1) x - uconv (pd 1 ρ) (fun y => v y 0) x| ≤ B := by
  have h1 := hw.2 (fun y => ρ (x - y)) (contDiff_translate hρ x) (hasCompactSupport_translate hρ x)
  have hi : ∀ i j : Fin 2, Integrable (fun y => pd i ρ (x - y) * v y j) volume := fun i j =>
    integrable_uconv (contDiff_pd hρ.smooth i).continuous (hasCompactSupport_pd hρ.compact i)
      (hl j) x
  have h3 : uconv ρ w x = ∫ y, w y * ρ (x - y) :=
    integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have h2 : uconv (pd 0 ρ) (fun y => v y 1) x - uconv (pd 1 ρ) (fun y => v y 0) x
      = uconv ρ w x := by
    rw [h3, ← neg_neg (∫ y, w y * ρ (x - y)), ← h1, ← integral_neg]
    unfold uconv
    rw [← integral_sub (hi 0 1) (hi 1 0)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hg : ∀ i : Fin 2, gradient (fun w => ρ (x - w)) y i = -pd i ρ (x - y) := fun i =>
      (gradient_apply _ _ i).trans (pd_comp_sub hρ.smooth i x y)
    change pd 0 ρ (x - y) * v y 1 - pd 1 ρ (x - y) * v y 0
      = -⟪v y, perp (gradient (fun w => ρ (x - w)) y)⟫_ℝ
    rw [inner_eq]
    change _ = -(v y 0 * (-(gradient (fun w => ρ (x - w)) y 1))
      + v y 1 * gradient (fun w => ρ (x - w)) y 0)
    rw [hg, hg]
    ring
  rw [h2]
  exact abs_uconv_le hρ hB x

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b) {ρ : Plane → ℝ} (hρ : IsMol ρ)
include h hρ

lemma PairData.contDiff_smd (i : Fin 2) : ContDiff ℝ ∞ (smd ρ a b i) :=
  contDiff_uconv hρ.smooth hρ.compact (h.difl i)

lemma PairData.abs_smd_le (i : Fin 2) (x : Plane) : |smd ρ a b i x| ≤ 2 * M :=
  abs_uconv_le hρ (h.difb i) x

lemma PairData.div_smd (x : Plane) : pd 0 (smd ρ a b 0) x + pd 1 (smd ρ a b 1) x = 0 := by
  have h1 := h.dif_div (contDiff_translate hρ x) (hasCompactSupport_translate hρ x)
  have h2 : ∀ k : Fin 2, pd k (smd ρ a b k) x
      = -∫ y, dif a b k y * pd k (fun y => ρ (x - y)) y := by
    intro k
    unfold smd
    rw [pd_uconv_left hρ.smooth hρ.compact (h.difl k), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change pd k ρ (x - y) * dif a b k y = -(dif a b k y * pd k (fun w => ρ (x - w)) y)
    rw [pd_comp_sub hρ.smooth]
    ring
  rw [h2, h2]
  linarith

lemma PairData.abs_curl_smd_le (x : Plane) :
    |pd 0 (smd ρ a b 1) x - pd 1 (smd ρ a b 0) x| ≤ W + 2 * M := by
  obtain ⟨w, hw, hwB⟩ := h.vort
  have h1 := abs_curl_uconv_le hρ h.al hw hwB x
  have h2 := abs_curl_uconv_le (B := 2 * M) hρ h.bl (hasWeakVorticity_of_smooth h.bs)
    (ae_of_all _ fun x => (abs_vorticity_le b x).trans (by linarith [(h.bM x).2])) x
  have h3 : ∀ i j : Fin 2, pd i (smd ρ a b j) x
      = uconv (pd i ρ) (fun y => a y j) x - uconv (pd i ρ) (fun y => b y j) x := by
    intro i j
    unfold smd
    rw [pd_uconv_left hρ.smooth hρ.compact (h.difl j)]
    exact uconv_sub (contDiff_pd hρ.smooth i).continuous (hasCompactSupport_pd hρ.compact i)
      (h.al j) (h.bl j) x
  rw [h3, h3]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma PairData.contDiff_locF {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (i : Fin 2) :
    ContDiff ℝ ∞ (locF ρ θ a b i) := hθ.mul (h.contDiff_smd hρ i)

omit h hρ in
lemma hasCompactSupport_locF {θ : Plane → ℝ} (hθ : HasCompactSupport θ) (i : Fin 2) :
    HasCompactSupport (locF ρ θ a b i) := hθ.mul_right

lemma PairData.pd_locF {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ) (k i : Fin 2) (x : Plane) :
    pd k (locF ρ θ a b i) x = θ x * pd k (smd ρ a b i) x + pd k θ x * smd ρ a b i x :=
  pd_mul hθ (h.contDiff_smd hρ i) k x

end

/-! ### The gradient of a compactly supported field -/

lemma integral_pd_eq_zero {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 2) : ∫ x, pd i f x = 0 :=
  integral_fderiv_apply_eq_zero (hf.of_le (by simp)) hc (basisVec i)

lemma integral_mul_pd {f h : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : ContDiff ℝ ∞ h) (i : Fin 2) : ∫ x, pd i f x * h x = -∫ x, f x * pd i h x := by
  have h1 := integral_pd_eq_zero (hf.mul hh) (hc.mul_right (f' := h)) i
  have i1 : Integrable (fun x => f x * pd i h x) volume :=
    (hf.continuous.mul (contDiff_pd hh i).continuous).integrable_of_hasCompactSupport hc.mul_right
  have i2 : Integrable (fun x => pd i f x * h x) volume :=
    ((contDiff_pd hf i).continuous.mul hh.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hc i).mul_right
  have h2 : ∫ x, pd i (fun y => f y * h y) x = (∫ x, f x * pd i h x) + ∫ x, pd i f x * h x := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun x => pd_mul hf hh i x)
  have h3 : ∫ x, pd i (fun y => f y * h y) x = 0 := h1
  linarith

/-- The `L²` norm of the gradient is the one of the divergence and the vorticity. -/
lemma integral_sq_pd {f h : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    (∫ x, pd 0 f x ^ 2) + (∫ x, pd 1 f x ^ 2) + ((∫ x, pd 0 h x ^ 2) + ∫ x, pd 1 h x ^ 2)
      = (∫ x, (pd 0 f x + pd 1 h x) ^ 2) + ∫ x, (pd 0 h x - pd 1 f x) ^ 2 := by
  have hsq : ∀ {u : Plane → ℝ}, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ i : Fin 2,
      Integrable (fun x => pd i u x ^ 2) volume := fun hu huc i =>
    integrable_sq_of_compact (contDiff_pd hu i).continuous (hasCompactSupport_pd huc i)
  have hpr : ∀ i j : Fin 2, Integrable (fun x => pd i f x * pd j h x) volume := fun i j =>
    ((contDiff_pd hf i).continuous.mul (contDiff_pd hh j).continuous
      ).integrable_of_hasCompactSupport (hasCompactSupport_pd hc i).mul_right
  have hcross : ∫ x, pd 0 f x * pd 1 h x = ∫ x, pd 1 f x * pd 0 h x := by
    rw [integral_mul_pd hf hc (contDiff_pd hh 1) 0, integral_mul_pd hf hc (contDiff_pd hh 0) 1]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
    change f x * secondPartial 0 1 h x = f x * secondPartial 1 0 h x
    rw [secondPartial_comm (hh.of_le two_le_infty)]
  have e1 : ∫ x, (pd 0 f x + pd 1 h x) ^ 2
      = (∫ x, pd 0 f x ^ 2) + 2 * (∫ x, pd 0 f x * pd 1 h x) + ∫ x, pd 1 h x ^ 2 := by
    have i1 : Integrable (fun x => pd 0 f x ^ 2 + 2 * (pd 0 f x * pd 1 h x)) volume :=
      (hsq hf hc 0).add ((hpr 0 1).const_mul 2)
    rw [← integral_const_mul, ← integral_add (hsq hf hc 0) ((hpr 0 1).const_mul 2),
      ← integral_add i1 (hsq hh hhc 1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (pd 0 f x + pd 1 h x) ^ 2
      = pd 0 f x ^ 2 + 2 * (pd 0 f x * pd 1 h x) + pd 1 h x ^ 2
    ring
  have e2 : ∫ x, (pd 0 h x - pd 1 f x) ^ 2
      = (∫ x, pd 0 h x ^ 2) - 2 * (∫ x, pd 1 f x * pd 0 h x) + ∫ x, pd 1 f x ^ 2 := by
    have i1 : Integrable (fun x => pd 0 h x ^ 2 - 2 * (pd 1 f x * pd 0 h x)) volume :=
      (hsq hh hhc 0).sub ((hpr 1 0).const_mul 2)
    rw [← integral_const_mul, ← integral_sub (hsq hh hhc 0) ((hpr 1 0).const_mul 2),
      ← integral_add i1 (hsq hf hc 1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (pd 0 h x - pd 1 f x) ^ 2
      = pd 0 h x ^ 2 - 2 * (pd 1 f x * pd 0 h x) + pd 1 f x ^ 2
    ring
  rw [e1, e2, hcross]
  ring

lemma integral_sq_le_etaMass (g : Cutoff) {z : Plane} {f : Plane → ℝ} {B : ℝ} (hf : Continuous f)
    (hs : ∀ x, 2 < ‖x - z‖ → f x = 0) (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ^ 2 ≤ B ^ 2 * etaMass g := by
  rw [← integral_eta_sq g z, ← integral_const_mul]
  refine integral_mono (integrable_sq_of_compact hf (hasCompactSupport_of_disc hs))
    ((integrable_eta_sq g z).const_mul _) fun x => ?_
  change f x ^ 2 ≤ B ^ 2 * eta g z x ^ 2
  by_cases hx : 2 < ‖x - z‖
  · rw [hs x hx, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [eta_eq_one g (not_lt.1 hx), one_pow, mul_one, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

/-- The gradient of the localized mollified difference is bounded in `L²` independently of the
mollification. -/
lemma PairData.integral_sq_pd_locF_le {M W K : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
    {ρ : Plane → ℝ} (hρ : IsMol ρ) (g : Cutoff) (z : Plane)
    (hK : ∀ (k : Fin 2) (x : Plane), |pd k (localCutoff g z) x| ≤ K) (k i : Fin 2) :
    ∫ x, pd k (locF ρ (localCutoff g z) a b i) x ^ 2
      ≤ (4 * M * K) ^ 2 * etaMass g + (W + 2 * M + 4 * M * K) ^ 2 * etaMass g := by
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  have hF := fun i => h.contDiff_locF hρ hθ i
  have hFc := fun i => hasCompactSupport_locF (ρ := ρ) (a := a) (b := b) hθc i
  have hs : ∀ (k i : Fin 2) (x : Plane), 2 < ‖x - z‖ →
      pd k (locF ρ (localCutoff g z) a b i) x = 0 := by
    intro k i x hx
    refine pd_eq_zero (z := z) (r := 3 / 2) (fun y hy => ?_) k (by linarith)
    change localCutoff g z y * _ = 0
    rw [localCutoff_eq_zero g hy, zero_mul]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have hprod : ∀ (k i : Fin 2) (x : Plane),
      |pd k (localCutoff g z) x * smd ρ a b i x| ≤ K * (2 * M) := by
    intro k i x
    rw [abs_mul]
    exact mul_le_mul (hK k x) (h.abs_smd_le hρ i x) (abs_nonneg _) hK0
  have hdiv : ∫ x, (pd 0 (locF ρ (localCutoff g z) a b 0) x
      + pd 1 (locF ρ (localCutoff g z) a b 1) x) ^ 2 ≤ (4 * M * K) ^ 2 * etaMass g := by
    refine integral_sq_le_etaMass g (z := z)
      ((contDiff_pd (hF 0) 0).continuous.add (contDiff_pd (hF 1) 1).continuous)
      (fun x hx => by rw [hs 0 0 x hx, hs 1 1 x hx, add_zero]) fun x => ?_
    have h1 : pd 0 (locF ρ (localCutoff g z) a b 0) x + pd 1 (locF ρ (localCutoff g z) a b 1) x
        = pd 0 (localCutoff g z) x * smd ρ a b 0 x
          + pd 1 (localCutoff g z) x * smd ρ a b 1 x := by
      rw [h.pd_locF hρ hθ, h.pd_locF hρ hθ]
      linear_combination localCutoff g z x * h.div_smd hρ x
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    linarith [hprod 0 0 x, hprod 1 1 x]
  have hcurl : ∫ x, (pd 0 (locF ρ (localCutoff g z) a b 1) x
      - pd 1 (locF ρ (localCutoff g z) a b 0) x) ^ 2
      ≤ (W + 2 * M + 4 * M * K) ^ 2 * etaMass g := by
    refine integral_sq_le_etaMass g (z := z)
      ((contDiff_pd (hF 1) 0).continuous.sub (contDiff_pd (hF 0) 1).continuous)
      (fun x hx => by rw [hs 0 1 x hx, hs 1 0 x hx, sub_zero]) fun x => ?_
    have h1 : pd 0 (locF ρ (localCutoff g z) a b 1) x - pd 1 (locF ρ (localCutoff g z) a b 0) x
        = localCutoff g z x * (pd 0 (smd ρ a b 1) x - pd 1 (smd ρ a b 0) x)
          + (pd 0 (localCutoff g z) x * smd ρ a b 1 x
            - pd 1 (localCutoff g z) x * smd ρ a b 0 x) := by
      rw [h.pd_locF hρ hθ, h.pd_locF hρ hθ]
      ring
    have h2 : |localCutoff g z x * (pd 0 (smd ρ a b 1) x - pd 1 (smd ρ a b 0) x)|
        ≤ W + 2 * M := by
      rw [abs_mul, abs_of_nonneg (localCutoff_nonneg g z x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (localCutoff_le_one g z x)).trans
        (h.abs_curl_smd_le hρ x)
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h3 := abs_sub (pd 0 (localCutoff g z) x * smd ρ a b 1 x)
      (pd 1 (localCutoff g z) x * smd ρ a b 0 x)
    linarith [hprod 0 1 x, hprod 1 0 x]
  have hsum := integral_sq_pd (hF 0) (hFc 0) (hF 1) (hFc 1)
  have hn : ∀ k i : Fin 2, 0 ≤ ∫ x, pd k (locF ρ (localCutoff g z) a b i) x ^ 2 := fun k i =>
    integral_nonneg fun _ => sq_nonneg _
  have h00 := hn 0 0
  have h01 := hn 0 1
  have h10 := hn 1 0
  have h11 := hn 1 1
  fin_cases k <;> fin_cases i
  · change ∫ x, pd 0 (locF ρ (localCutoff g z) a b 0) x ^ 2 ≤ _; linarith
  · change ∫ x, pd 0 (locF ρ (localCutoff g z) a b 1) x ^ 2 ≤ _; linarith
  · change ∫ x, pd 1 (locF ρ (localCutoff g z) a b 0) x ^ 2 ≤ _; linarith
  · change ∫ x, pd 1 (locF ρ (localCutoff g z) a b 1) x ^ 2 ≤ _; linarith

/-! ### The energy near the disc -/

/-- The weighted energy of the difference. -/
def wen (z : Plane) (a b : Plane → Plane) : ℝ := ∫ x, wgt z x * ‖a x - b x‖ ^ 2

section
variable {M W : ℝ} {a b : Plane → Plane} (h : PairData M W a b)
include h

lemma PairData.norm_sub_sq (x : Plane) : ‖a x - b x‖ ^ 2 = dif a b 0 x ^ 2 + dif a b 1 x ^ 2 :=
  norm_sq_eq (a x - b x)

lemma PairData.integrable_wen (z : Plane) :
    Integrable (fun x => wgt z x * ‖a x - b x‖ ^ 2) volume := by
  have hm : AEStronglyMeasurable (fun x => ‖a x - b x‖ ^ 2) volume := (h.am.sub h.bm).norm.pow 2
  refine ((integrable_wgt z).mul_const ((2 * M) ^ 2)).mono'
    ((continuous_wgt z).aestronglyMeasurable.mul hm) ?_
  filter_upwards [h.aM] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (wgt_nonneg z x) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (wgt_nonneg z x)
  linarith [norm_sub_le (a x) (b x), (h.bM x).1]

lemma PairData.integrable_wgt_dif (z : Plane) (i : Fin 2) :
    Integrable (fun x => wgt z x * dif a b i x ^ 2) volume := by
  refine (h.integrable_wen z).mono'
    ((continuous_wgt z).aestronglyMeasurable.mul ((h.difm i).pow 2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (wgt_nonneg z x) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (wgt_nonneg z x)
  rw [h.norm_sub_sq x]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma PairData.integral_wgt_dif_le (z : Plane) (i : Fin 2) :
    ∫ x, wgt z x * dif a b i x ^ 2 ≤ wen z a b := by
  refine integral_mono (h.integrable_wgt_dif z i) (h.integrable_wen z) fun x => ?_
  refine mul_le_mul_of_nonneg_left ?_ (wgt_nonneg z x)
  rw [h.norm_sub_sq x]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma PairData.wen_nonneg (z : Plane) : 0 ≤ wen z a b :=
  integral_nonneg fun x => mul_nonneg (wgt_nonneg z x) (sq_nonneg _)

variable {ρ : Plane → ℝ} (hρ : IsMol ρ)
include hρ

lemma PairData.integrable_eta_smd (g : Cutoff) (z : Plane) (i : Fin 2) :
    Integrable (fun x => eta g z x * smd ρ a b i x ^ 2) volume :=
  ((contDiff_eta g z).continuous.mul ((h.contDiff_smd hρ i).continuous.pow 2)
    ).integrable_of_hasCompactSupport (hasCompactSupport_eta g z).mul_right

lemma PairData.integral_eta_smd_le (g : Cutoff) (z : Plane) (i : Fin 2) :
    ∫ x, eta g z x * smd ρ a b i x ^ 2 ≤ wen z a b := by
  have hη := (contDiff_eta g z).continuous
  have hηc := hasCompactSupport_eta g z
  have hl := locallyIntegrable_sq (h.difm i) (h.difb i)
  have h1 := uconv_symm_of_even hρ.smooth.continuous hρ.compact hρ.even hl hη hηc
  have c1 : Continuous (uconv ρ (eta g z)) :=
    (contDiff_uconv hρ.smooth hρ.compact hη.locallyIntegrable).continuous
  have h2 : ∫ x, eta g z x * smd ρ a b i x ^ 2
      ≤ ∫ x, uconv ρ (fun y => dif a b i y ^ 2) x * eta g z x := by
    refine integral_mono (h.integrable_eta_smd hρ g z i)
      (((contDiff_uconv hρ.smooth hρ.compact hl).continuous.mul hη
        ).integrable_of_hasCompactSupport hηc.mul_left) fun x => ?_
    change eta g z x * smd ρ a b i x ^ 2 ≤ uconv ρ (fun y => dif a b i y ^ 2) x * eta g z x
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_uconv_le hρ (h.difm i) (h.difb i) x) (eta_nonneg g z x)
  have h3 : ∫ y, dif a b i y ^ 2 * uconv ρ (eta g z) y ≤ ∫ x, wgt z x * dif a b i x ^ 2 := by
    refine integral_mono (integrable_mul_test hl c1 (hasCompactSupport_uconv hρ.compact hηc))
      (h.integrable_wgt_dif z i) fun x => ?_
    change dif a b i x ^ 2 * uconv ρ (eta g z) x ≤ wgt z x * dif a b i x ^ 2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hx : ‖x - z‖ ≤ 5
    · rw [wgt_eq_one hx]
      refine (le_abs_self _).trans (abs_uconv_le hρ (ae_of_all _ fun y => ?_) x)
      rw [abs_of_nonneg (eta_nonneg g z y)]
      exact eta_le_one g z y
    · rw [uconv_eq_zero (z := z) (r := 4) (s := 1 / 4) hρ.supp (fun y hy => eta_eq_zero g hy)
        (by linarith [not_le.1 hx])]
      exact wgt_nonneg z x
  exact h2.trans ((h1.le.trans h3).trans (h.integral_wgt_dif_le z i))

lemma PairData.integral_sq_locF_le (g : Cutoff) (z : Plane) (i : Fin 2) :
    ∫ x, locF ρ (localCutoff g z) a b i x ^ 2 ≤ wen z a b := by
  refine le_trans (integral_mono (integrable_sq_of_compact
    (h.contDiff_locF hρ (contDiff_localCutoff g z) i).continuous
    (hasCompactSupport_locF (hasCompactSupport_localCutoff g z) i))
    (h.integrable_eta_smd hρ g z i) fun x => ?_) (h.integral_eta_smd_le hρ g z i)
  change (localCutoff g z x * smd ρ a b i x) ^ 2 ≤ eta g z x * smd ρ a b i x ^ 2
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hx : 3 / 2 < ‖x - z‖
  · rw [localCutoff_eq_zero g hx, zero_pow two_ne_zero]
    exact eta_nonneg g z x
  · rw [eta_eq_one g (by linarith [not_lt.1 hx])]
    exact pow_le_one₀ (localCutoff_nonneg g z x) (localCutoff_le_one g z x)

lemma PairData.integral_sq_test_le (g : Cutoff) (z : Plane) (i : Fin 2) :
    ∫ x, uconv ρ (locF ρ (localCutoff g z) a b i) x ^ 2 ≤ wen z a b :=
  (integral_sq_uconv_le hρ (h.contDiff_locF hρ (contDiff_localCutoff g z) i).continuous
    (hasCompactSupport_locF (hasCompactSupport_localCutoff g z) i)).trans
    (h.integral_sq_locF_le hρ g z i)

end

end NestedVortices
