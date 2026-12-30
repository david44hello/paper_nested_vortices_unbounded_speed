-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.HeatVortexBounds
public import NestedVortices.FlowBounds
public import NestedVortices.Series

/-!
# Proof of Proposition 5.1: the approximate solution and its residual
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The approximate solution `u^a = ∑ V_j^ν(x - X_j(t), t)`, where `V_j^ν` is the heat flow of
`V_j`. -/
def approxFlow (g : Cutoff) (J : ℕ) (ν t : ℝ) (x : Plane) : Plane :=
  ∑ j ∈ Finset.Icc 1 J, heatVortex g (ν * t / 81 ^ j) (((9 : ℝ) ^ j)⁻¹ • (x - centre J j t))

/-! ### The data of the unit vortex -/

private lemma residual_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L M : E →L[ℝ] F) (x : E) :
    (L + M) x = L x + M x := rfl

private lemma residual_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L M : E →L[ℝ] F) (x : E) :
    (L - M) x = L x - M x := rfl

private lemma residual_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (L : E →L[ℝ] F) (x : E) :
    (c • L) x = c • L x := rfl

private abbrev residual_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → Plane → E) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ)

/-- We keep the two Gaussian estimates with their original constants, and choose a common
smaller exponent `d`. The extra room in `K` will absorb translations and linear growth. -/
private structure residual_data (g : Cutoff) where
  F : ℝ → Plane → ℝ
  P : ℝ → Plane → ℝ
  a : ℝ
  A : ℝ
  c : ℝ
  C : ℝ
  d : ℝ
  K : ℝ
  ha : 0 < a
  hA : 0 < A
  hc : 0 < c
  hC : 0 < C
  hd : 0 < d
  hd_one : d ≤ 1
  hK : 0 < K
  hda : 8 * d ≤ a
  hdc : 8 * d ≤ c
  hlarge : 4 + C + ‖perpL‖ + d⁻¹ ≤ K
  hweight : (2 + C + A) * Real.exp (25 * d) ≤ K
  smoothV : residual_smooth (heatVortex g)
  smoothF : residual_smooth F
  smoothP : residual_smooth P
  heat : ∀ s, 0 < s → ∀ y,
    deriv (fun σ => heatVortex g σ y) s = Δ (heatVortex g s) y
  stream : ∀ s, 0 < s → ∀ y, heatVortex g s y = perp (gradient (F s) y)
  diagonal : ∀ s, 0 < s → ∀ y,
    fderiv ℝ (heatVortex g s) y (heatVortex g s y) = -gradient (P s) y
  swirl : ∀ s, 0 < s → ∀ y,
    fderiv ℝ (heatVortex g s) y (perp y) = perp (heatVortex g s y)
  div : ∀ s, 0 < s → ∀ y, divergence (heatVortex g s) y = 0
  potentials : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y,
    |F s y| ≤ A * Real.exp (-a * ‖y‖ ^ 2) ∧
      |P s y| ≤ A * Real.exp (-a * ‖y‖ ^ 2)
  bounded : ∀ s, 0 < s → ∀ y,
    ‖heatVortex g s y‖ ≤ 2 ∧ ‖fderiv ℝ (heatVortex g s) y‖ ≤ C
  core : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, ‖y‖ ≤ 7 / 5 →
    ‖heatVortex g s y - perp y‖ ≤ C * Real.exp (-c / s) ∧
      ‖fderiv ℝ (heatVortex g s) y - perpL‖ ≤ C * Real.exp (-c / s)
  tail : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y, 11 / 5 ≤ ‖y‖ →
    ‖heatVortex g s y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2 / s) ∧
      ‖fderiv ℝ (heatVortex g s) y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2 / s)

private lemma residual_get_data (g : Cutoff) : Nonempty (residual_data g) := by
  obtain ⟨F, P, a, A, ha, hA, hV, hF, hP, hheat, hstream, hdiag, hswirl, hdiv, hpot⟩ :=
    exists_heatVortex_structure g
  obtain ⟨c, C, hc, hC, hb, hcore, htail, -⟩ := exists_heatVortex_bounds g
  let d : ℝ := min (min a c) 1 / 8
  have hd : 0 < d := div_pos (lt_min (lt_min ha hc) one_pos) (by norm_num)
  have hd1 : d ≤ 1 := by
    dsimp [d]
    linarith [min_le_right (min a c) 1]
  have hda : 8 * d ≤ a := by
    dsimp [d]
    linarith [min_le_left a c, min_le_left (min a c) 1]
  have hdc : 8 * d ≤ c := by
    dsimp [d]
    linarith [min_le_right a c, min_le_left (min a c) 1]
  let K : ℝ := max (4 + C + ‖perpL‖ + d⁻¹) ((2 + C + A) * Real.exp (25 * d))
  have hK : 0 < K := lt_max_of_lt_left (by positivity)
  exact ⟨⟨F, P, a, A, c, C, d, K, ha, hA, hc, hC, hd, hd1, hK, hda, hdc,
    le_max_left _ _, le_max_right _ _, hV, hF, hP, hheat, hstream, hdiag, hswirl, hdiv,
    hpot, hb, hcore, htail⟩⟩

variable {g : Cutoff}

private lemma residual_C_le (H : residual_data g) : H.C ≤ H.K := by
  have hd := H.hd
  have hi : 0 ≤ H.d⁻¹ := by positivity
  linarith [H.hlarge, norm_nonneg perpL]

/-! ### Smoothness and differentiation of sums -/

private lemma residual_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Plane → E} (hu : residual_smooth u) {t : ℝ} (ht : 0 < t) (x : Plane) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) (t, x) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    isOpen_Ioi.prod isOpen_univ
  exact hu.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ x⟩)

private lemma residual_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Plane → E} (hu : residual_smooth u) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (u t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h : ContDiff ℝ ∞ (fun y : Plane => (t, y)) :=
    contDiff_const.prodMk contDiff_id
  exact (residual_at hu ht x).comp x h.contDiffAt

private lemma residual_smooth_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (u : ℕ → ℝ → Plane → E) (hu : ∀ i, residual_smooth (u i)) :
    residual_smooth (fun t x => ∑ i ∈ s, u i t x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

/-- A space derivative applied to a smooth field is smooth on the positive-time half-space. -/
private lemma residual_smooth_apply {u v : ℝ → Plane → Plane}
    (hu : residual_smooth u) (hv : residual_smooth v) :
    residual_smooth (fun t x => fderiv ℝ (u t) x (v t x)) := by
  let G : ℝ × Plane → Plane := fun z => u z.1 z.2
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) :=
    isOpen_Ioi.prod isOpen_univ
  rintro ⟨t, x⟩ hx
  have ht : 0 < t := hx.1
  have hG : ContDiffAt ℝ ∞ G (t, x) := residual_at hu ht x
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ G) (t, x) :=
    hG.fderiv_right (by simp)
  have harg : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => ((0 : ℝ), v z.1 z.2)) (t, x) :=
    contDiffAt_const.prodMk (residual_at hv ht x)
  have h : ContDiffAt ℝ ∞
      (fun z : ℝ × Plane => fderiv ℝ G z (0, v z.1 z.2)) (t, x) :=
    hD.clm_apply harg
  have he : (fun z : ℝ × Plane => fderiv ℝ (u z.1) z.2 (v z.1 z.2))
      =ᶠ[𝓝 (t, x)] (fun z => fderiv ℝ G z (0, v z.1 z.2)) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    have hd : DifferentiableAt ℝ G (z.1, z.2) :=
      (residual_at hu (show 0 < z.1 from hz.1) z.2).differentiableAt (by simp)
    exact fderiv_slice hd (v z.1 z.2)
  exact (h.congr_of_eventuallyEq he).contDiffWithinAt

private lemma residual_deriv_sum (s : Finset ℕ) (u : ℕ → ℝ → Plane) (p : ℕ → Plane)
    (t : ℝ) (hu : ∀ i ∈ s, HasDerivAt (u i) (p i) t) :
    HasDerivAt (fun r => ∑ i ∈ s, u i r) (∑ i ∈ s, p i) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi' := hu i (Finset.mem_insert_self _ _)
    have hs := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
    exact hi'.add hs

private lemma residual_fderiv_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (u : ℕ → Plane → E) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : Plane) :
    fderiv ℝ (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, fderiv ℝ (u i) x := by
  have h : HasFDerivAt (fun y => ∑ i ∈ s, u i y) (∑ i ∈ s, fderiv ℝ (u i) x) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact ((hu i).differentiable (by simp) x).hasFDerivAt
  exact h.fderiv

private lemma residual_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (L : ℕ → Plane →L[ℝ] E) (v : Plane) :
    (∑ i ∈ s, L i) v = ∑ i ∈ s, L i v :=
  map_sum (ContinuousLinearMap.apply ℝ E v) L s

private lemma residual_gradient_sum (s : Finset ℕ) (u : ℕ → Plane → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : Plane) :
    gradient (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, gradient (u i) x := by
  unfold gradient
  rw [residual_fderiv_sum s u hu x, map_sum]

private lemma residual_divergence_sum (s : Finset ℕ) (u : ℕ → Plane → Plane)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : Plane) :
    divergence (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, divergence (u i) x := by
  have hc : ∀ k : Fin 2,
      (∑ i ∈ s, fderiv ℝ (u i) x (basisVec k)) k =
        ∑ i ∈ s, fderiv ℝ (u i) x (basisVec k) k := by
    intro k
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k)
      (fun i => fderiv ℝ (u i) x (basisVec k)) s
  unfold divergence
  rw [residual_fderiv_sum s u hu x, residual_sum_apply, residual_sum_apply, hc, hc,
    Finset.sum_add_distrib]

private lemma residual_laplacian_sum (s : Finset ℕ) (u : ℕ → Plane → Plane)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (x : Plane) :
    Δ (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, Δ (u i) x := by
  have hsum : ContDiff ℝ ∞ (fun y => ∑ i ∈ s, u i y) :=
    ContDiff.sum fun i _ => hu i
  have hD : ∀ (i : ℕ) (k : Fin 2),
      ContDiff ℝ ∞ (fun y => fderiv ℝ (u i) y (basisVec k)) := fun i k =>
    ((hu i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : ∀ k : Fin 2,
      (fun y => fderiv ℝ (fun z => ∑ i ∈ s, u i z) y (basisVec k)) =
        (fun y => ∑ i ∈ s, fderiv ℝ (u i) y (basisVec k)) := by
    intro k
    funext y
    rw [residual_fderiv_sum s u hu y, residual_sum_apply]
  rw [laplacian_eq_sum (hsum.of_le two_le_infty)]
  calc
    _ = ∑ k : Fin 2, ∑ i ∈ s,
          fderiv ℝ (fun y => fderiv ℝ (u i) y (basisVec k)) x (basisVec k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [he k, residual_fderiv_sum s
          (fun i y => fderiv ℝ (u i) y (basisVec k)) (fun i => hD i k) x,
          residual_sum_apply]
    _ = ∑ i ∈ s, ∑ k : Fin 2,
          fderiv ℝ (fun y => fderiv ℝ (u i) y (basisVec k)) x (basisVec k) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ =>
        (laplacian_eq_sum ((hu i).of_le two_le_infty) x).symm

/-! ### The motion of the centres -/

private def residual_move (J i : ℕ) (t : ℝ) : Plane :=
  ∑ j ∈ Finset.Ioc i J, ((9 : ℝ) ^ j)⁻¹ • perp (centre J i t - centre J j t)

private lemma residual_contDiff_unitVec : ContDiff ℝ ∞ unitVec := by
  have h : unitVec = fun a => rot a (unitVec 0) := by
    funext a
    rw [rot_unitVec, zero_add]
  rw [h]
  exact contDiff_rot contDiff_id contDiff_const

private lemma residual_contDiff_centre (J i : ℕ) : ContDiff ℝ ∞ (centre J i) := by
  unfold centre
  refine ContDiff.sum fun j _ => ?_
  have ha : ContDiff ℝ ∞ (angle J j) := by
    unfold angle
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  exact (residual_contDiff_unitVec.comp ha).const_smul _

private lemma residual_deriv_centre (J i : ℕ) (t : ℝ) :
    HasDerivAt (centre J i) (residual_move J i t) t := by
  have hc := sum_core (J := J) (k := i) t (centre J i t)
  rw [sub_self, perp_zero, smul_zero, add_zero] at hc
  unfold residual_move
  rw [hc]
  unfold centre
  refine residual_deriv_sum (Finset.Ioc i J)
    (fun j r => ((9 : ℝ) ^ j) • unitVec (angle J j r))
    (fun j => levelCoeff J j • perp (unitVec (angle J j t))) t ?_
  intro j hj
  have ha : HasDerivAt (angle J j) (angularSpeed J j) t := by
    unfold angle
    simpa only [mul_one] using
      ((hasDerivAt_id' t).const_mul (angularSpeed J j)).const_add (j * Real.pi)
  have he : HasDerivAt (fun r => unitVec (angle J j r))
      (angularSpeed J j • perp (unitVec (angle J j t))) t := by
    have h := hasDerivAt_rot ha (hasDerivAt_const t (unitVec 0))
    simpa only [rot_unitVec, zero_add, rot_zero_vec, add_zero] using h
  have hcoeff : levelCoeff J j = (9 : ℝ) ^ j * angularSpeed J j := by
    rw [← levelCoeff_eq (Finset.mem_Ioc.1 hj).2, ← Finset.mul_sum]
    rfl
  rw [hcoeff, ← smul_smul]
  exact he.const_smul ((9 : ℝ) ^ j)

private lemma residual_sum_inv (J : ℕ) :
    ∑ i ∈ Finset.Icc 1 J, ((9 : ℝ) ^ i)⁻¹ ≤ 1 := by
  change ∑ i ∈ Finset.Ioc 0 J, ((9 : ℝ) ^ i)⁻¹ ≤ 1
  exact (sum_Ioc_inv_pow_le 0 J).trans (by norm_num)

private lemma residual_pow81 (i : ℕ) : (81 : ℝ) ^ i = ((9 : ℝ) ^ i) ^ 2 := by
  calc
    (81 : ℝ) ^ i = ((9 : ℝ) ^ 2) ^ i := by norm_num
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 i]

/-! ### Space and time rescaling -/

private def residual_s (i : ℕ) (ν t : ℝ) : ℝ := ν * t / 81 ^ i

private def residual_y (J i : ℕ) (t : ℝ) (x : Plane) : Plane :=
  ((9 : ℝ) ^ i)⁻¹ • (x - centre J i t)

private def residual_V (g : Cutoff) (J i : ℕ) (ν t : ℝ) (x : Plane) : Plane :=
  heatVortex g (residual_s i ν t) (residual_y J i t x)

private def residual_R (g : Cutoff) (J i : ℕ) (ν t : ℝ) (x : Plane) : Plane :=
  residual_V g J i ν t x - perp (residual_y J i t x)

private def residual_rate (J i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioc i J, ((9 : ℝ) ^ j)⁻¹

private def residual_coeff (J i : ℕ) : ℝ :=
  2 * residual_rate J i * 9 ^ i

private def residual_q (H : residual_data g) (J i : ℕ) (ν t : ℝ) (x : Plane) : ℝ :=
  H.P (residual_s i ν t) (residual_y J i t x)
    + residual_coeff J i * H.F (residual_s i ν t) (residual_y J i t x)

private def residual_pa (H : residual_data g) (J : ℕ) (ν t : ℝ) (x : Plane) : ℝ :=
  ∑ i ∈ Finset.Icc 1 J, residual_q H J i ν t x

private def residual_pair (g : Cutoff) (J i j : ℕ) (ν t : ℝ) (x : Plane) : Plane :=
  fderiv ℝ (residual_V g J i ν t) x (residual_R g J j ν t x)
    + fderiv ℝ (residual_R g J j ν t) x (residual_V g J i ν t x)

private def residual_E (g : Cutoff) (J : ℕ) (ν t : ℝ) (x : Plane) : Plane :=
  ∑ i ∈ Finset.Icc 1 J, ∑ j ∈ Finset.Ioc i J, residual_pair g J i j ν t x

private lemma residual_s_pos (i : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    0 < residual_s i ν t := by
  unfold residual_s
  positivity

private lemma residual_s_le (i : ℕ) {ν t U : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (htU : ν * t ≤ U) : residual_s i ν t ≤ U := by
  unfold residual_s
  exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 81))).trans htU

private lemma residual_coeff_bounds (J i : ℕ) :
    0 ≤ residual_coeff J i ∧ residual_coeff J i ≤ 1 := by
  have h0 : 0 ≤ residual_rate J i := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : residual_rate J i ≤ 1 / 8 * ((9 : ℝ) ^ i)⁻¹ := sum_Ioc_inv_pow_le i J
  unfold residual_coeff
  refine ⟨by positivity, ?_⟩
  calc
    2 * residual_rate J i * 9 ^ i ≤ 2 * (1 / 8 * ((9 : ℝ) ^ i)⁻¹) * 9 ^ i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    _ = 1 / 4 := by field_simp <;> norm_num
    _ ≤ 1 := by norm_num

private lemma residual_coeff_cancel (J i : ℕ) :
    residual_coeff J i * ((9 : ℝ) ^ i)⁻¹ = 2 * residual_rate J i := by
  unfold residual_coeff
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma residual_contDiff_y (J i : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => residual_y J i z.1 z.2) := by
  unfold residual_y
  exact (contDiff_snd.sub ((residual_contDiff_centre J i).comp contDiff_fst)).const_smul _

private lemma residual_smooth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Plane → E} (hu : residual_smooth u) (J i : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (fun t x => u (residual_s i ν t) (residual_y J i t x)) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × Plane => residual_s i ν z.1) := by
    unfold residual_s
    exact (contDiff_const.mul contDiff_fst).div_const _
  have hmap : ContDiff ℝ ∞
      (fun z : ℝ × Plane => (residual_s i ν z.1, residual_y J i z.1 z.2)) :=
    hs.prodMk (residual_contDiff_y J i)
  rintro ⟨t, x⟩ hx
  have ht : 0 < t := hx.1
  exact ((residual_at hu (residual_s_pos i hν ht) (residual_y J i t x)).comp
    (t, x) hmap.contDiffAt).contDiffWithinAt

private lemma residual_smooth_V (H : residual_data g) (J i : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_V g J i ν) :=
  residual_smooth_comp H.smoothV J i hν

private lemma residual_smooth_R (H : residual_data g) (J i : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_R g J i ν) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Plane => perp (residual_y J i z.1 z.2)) :=
    perpL.contDiff.comp (residual_contDiff_y J i)
  exact (residual_smooth_V H J i hν).sub h.contDiffOn

private lemma residual_smooth_q (H : residual_data g) (J i : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_q H J i ν) :=
  (residual_smooth_comp H.smoothP J i hν).add
    (contDiffOn_const.mul (residual_smooth_comp H.smoothF J i hν))

private lemma residual_smooth_flow (H : residual_data g) (J : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (approxFlow g J ν) :=
  residual_smooth_sum (Finset.Icc 1 J) (fun i => residual_V g J i ν)
    (fun i => residual_smooth_V H J i hν)

private lemma residual_smooth_pa (H : residual_data g) (J : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_pa H J ν) :=
  residual_smooth_sum (Finset.Icc 1 J) (fun i => residual_q H J i ν)
    (fun i => residual_smooth_q H J i hν)

private lemma residual_smooth_pair (H : residual_data g) (J i j : ℕ)
    {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_pair g J i j ν) := by
  have hi := residual_smooth_V H J i hν
  have hj := residual_smooth_R H J j hν
  exact (residual_smooth_apply hi hj).add (residual_smooth_apply hj hi)

private lemma residual_smooth_E (H : residual_data g) (J : ℕ) {ν : ℝ} (hν : 0 < ν) :
    residual_smooth (residual_E g J ν) := by
  refine residual_smooth_sum (Finset.Icc 1 J)
    (fun i t x => ∑ j ∈ Finset.Ioc i J, residual_pair g J i j ν t x) ?_
  intro i
  exact residual_smooth_sum (Finset.Ioc i J) (fun j => residual_pair g J i j ν)
    (fun j => residual_smooth_pair H J i j hν)

/-! ### Space derivatives of a translated dilation -/

private lemma residual_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : ContDiff ℝ ∞ f) (a : ℝ) (b x : Plane) :
    fderiv ℝ (fun y => f (a • (y - b))) x = a • fderiv ℝ f (a • (x - b)) := by
  have h1 : HasFDerivAt (fun y : Plane => a • (y - b))
      (a • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const b).const_smul a
  have h2 : HasFDerivAt (fun y => f (a • (y - b)))
      ((fderiv ℝ f (a • (x - b))).comp (a • ContinuousLinearMap.id ℝ Plane)) x :=
    HasFDerivAt.comp x ((hf.differentiable (by simp)) _).hasFDerivAt h1
  rw [h2.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ f (a • (x - b)) (a • v) = a • fderiv ℝ f (a • (x - b)) v
  rw [map_smul]

private lemma residual_laplacian_affine {f : Plane → Plane} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (b x : Plane) :
    Δ (fun y => f (a • (y - b))) x = a ^ 2 • Δ f (a • (x - b)) := by
  have hz : ContDiff ℝ ∞ (fun y : Plane => a • (y - b)) :=
    (contDiff_id.sub contDiff_const).const_smul a
  have hg : ContDiff ℝ ∞ (fun y => f (a • (y - b))) := hf.comp hz
  rw [laplacian_eq_sum (hg.of_le two_le_infty),
    laplacian_eq_sum (hf.of_le two_le_infty), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let G : Plane → Plane := fun y => fderiv ℝ f y (basisVec k)
  have hG : ContDiff ℝ ∞ G :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : (fun y => fderiv ℝ (fun z => f (a • (z - b))) y (basisVec k))
      = fun y => a • G (a • (y - b)) := by
    funext y
    rw [residual_affine hf a b y]
    rfl
  have h1 : DifferentiableAt ℝ (fun y => G (a • (y - b))) x :=
    (hG.comp hz).differentiable (by simp) x
  have h2 : HasFDerivAt (fun y => a • G (a • (y - b)))
      (a • fderiv ℝ (fun y => G (a • (y - b))) x) x :=
    h1.hasFDerivAt.const_smul a
  rw [he, h2.fderiv, residual_affine hG a b x]
  change a • (a • fderiv ℝ G (a • (x - b)) (basisVec k)) =
    a ^ 2 • fderiv ℝ G (a • (x - b)) (basisVec k)
  rw [smul_smul, pow_two]

private lemma residual_DV (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_V g J i ν t) x =
      ((9 : ℝ) ^ i)⁻¹ •
        fderiv ℝ (heatVortex g (residual_s i ν t)) (residual_y J i t x) :=
  residual_affine (residual_slice H.smoothV (residual_s_pos i hν ht))
    _ (centre J i t) x

private lemma residual_DR (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_R g J i ν t) x =
      ((9 : ℝ) ^ i)⁻¹ •
        (fderiv ℝ (heatVortex g (residual_s i ν t)) (residual_y J i t x) - perpL) := by
  let s := residual_s i ν t
  let y := residual_y J i t x
  have hv : ContDiff ℝ ∞ (heatVortex g s) :=
    residual_slice H.smoothV (residual_s_pos i hν ht)
  have hr : ContDiff ℝ ∞ (fun z => heatVortex g s z - perpL z) :=
    hv.sub perpL.contDiff
  have hd : HasFDerivAt (fun z => heatVortex g s z - perpL z)
      (fderiv ℝ (heatVortex g s) y - perpL) y :=
    ((hv.differentiable (by simp)) y).hasFDerivAt.sub perpL.hasFDerivAt
  have h := residual_affine hr (((9 : ℝ) ^ i)⁻¹) (centre J i t) x
  change fderiv ℝ (residual_R g J i ν t) x =
    ((9 : ℝ) ^ i)⁻¹ • fderiv ℝ (fun z => heatVortex g s z - perpL z) y at h
  rw [h, hd.fderiv]

private lemma residual_DR_sub (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_R g J i ν t) x =
      fderiv ℝ (residual_V g J i ν t) x - ((9 : ℝ) ^ i)⁻¹ • perpL := by
  rw [residual_DR H J i hν ht, residual_DV H J i hν ht, smul_sub]

private lemma residual_lap_V (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    Δ (residual_V g J i ν t) x =
      (((9 : ℝ) ^ i)⁻¹) ^ 2 •
        Δ (heatVortex g (residual_s i ν t)) (residual_y J i t x) :=
  residual_laplacian_affine (residual_slice H.smoothV (residual_s_pos i hν ht))
    _ (centre J i t) x

private lemma residual_div_V (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    divergence (residual_V g J i ν t) x = 0 := by
  have h := H.div _ (residual_s_pos i hν ht) (residual_y J i t x)
  unfold divergence at h ⊢
  rw [residual_DV H J i hν ht]
  simp only [residual_smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_add, h, mul_zero]

private lemma residual_swirl_V (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_V g J i ν t) x (perp (x - centre J i t)) =
      perp (residual_V g J i ν t x) := by
  rw [residual_DV H J i hν ht, residual_smul_apply, ← map_smul, ← perp_smul]
  exact H.swirl _ (residual_s_pos i hν ht) (residual_y J i t x)

/-! ### The heat equation in moving coordinates -/

private lemma residual_dt_V (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    HasDerivAt (fun r => residual_V g J i ν r x)
      (ν • Δ (residual_V g J i ν t) x
        - fderiv ℝ (residual_V g J i ν t) x (residual_move J i t)) t := by
  let a : ℝ := ((9 : ℝ) ^ i)⁻¹
  let s : ℝ := residual_s i ν t
  let y : Plane := residual_y J i t x
  let m : Plane := residual_move J i t
  let G : ℝ × Plane → Plane := fun z => heatVortex g z.1 z.2
  have hs : 0 < s := residual_s_pos i hν ht
  have hG : DifferentiableAt ℝ G (s, y) :=
    (residual_at H.smoothV hs y).differentiableAt (by simp)
  have hdt : HasDerivAt (fun r => residual_s i ν r) (ν / 81 ^ i) t := by
    unfold residual_s
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ν).div_const ((81 : ℝ) ^ i)
  have hdy : HasDerivAt (fun r => residual_y J i r x) (a • (-m)) t := by
    have h1 : HasDerivAt (fun r => x - centre J i r) (-m) t := by
      exact (residual_deriv_centre J i t).const_sub x
    exact h1.const_smul a
  have hz : HasDerivAt (fun r => (residual_s i ν r, residual_y J i r x))
      (ν / 81 ^ i, a • (-m)) t := hdt.prodMk hdy
  have hcomp : HasDerivAt (fun r => residual_V g J i ν r x)
      (fderiv ℝ G (s, y) (ν / 81 ^ i, a • (-m))) t :=
    HasFDerivAt.comp_hasDerivAt t
      (f := fun r => (residual_s i ν r, residual_y J i r x))
      (l := G) hG.hasFDerivAt hz
  have e1 : fderiv ℝ G (s, y) (1, 0) = Δ (heatVortex g s) y := by
    have h : deriv (fun r => heatVortex g r y) s = fderiv ℝ G (s, y) (1, 0) :=
      (hasDerivAt_slice hG).deriv
    exact h.symm.trans (H.heat s hs y)
  have e2 : fderiv ℝ G (s, y) (0, a • (-m)) =
      fderiv ℝ (heatVortex g s) y (a • (-m)) :=
    (fderiv_slice hG (a • (-m))).symm
  have escale : ν * a ^ 2 = ν / 81 ^ i := by
    dsimp [a]
    rw [inv_pow, residual_pow81, div_eq_mul_inv]
  have e3 : (ν / 81 ^ i, a • (-m)) =
      (ν / 81 ^ i) • ((1, 0) : ℝ × Plane) + (0, a • (-m)) := by
    ext <;> simp
  rw [residual_lap_V H J i hν ht, residual_DV H J i hν ht,
    residual_smul_apply, smul_smul]
  change HasDerivAt (fun r => residual_V g J i ν r x)
    ((ν * a ^ 2) • Δ (heatVortex g s) y - a • fderiv ℝ (heatVortex g s) y m) t
  rw [escale]
  refine hcomp.congr_deriv ?_
  rw [e3, map_add, map_smul, e1, e2, map_smul, map_neg, smul_neg, sub_eq_add_neg]

/-! ### Pressure and the cancellation of rigid rotations -/

private lemma residual_grad_q (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    gradient (residual_q H J i ν t) x =
      ((9 : ℝ) ^ i)⁻¹ •
        gradient (H.P (residual_s i ν t)) (residual_y J i t x)
      + (2 * residual_rate J i) •
        gradient (H.F (residual_s i ν t)) (residual_y J i t x) := by
  let s := residual_s i ν t
  let a : ℝ := ((9 : ℝ) ^ i)⁻¹
  let b := centre J i t
  let p : Plane → ℝ := fun z => H.P s (a • (z - b))
  let f : Plane → ℝ := fun z => H.F s (a • (z - b))
  have hs : 0 < s := residual_s_pos i hν ht
  have hp := residual_slice H.smoothP hs
  have hf := residual_slice H.smoothF hs
  have hz : ContDiff ℝ ∞ (fun z : Plane => a • (z - b)) :=
    (contDiff_id.sub contDiff_const).const_smul a
  have dp : DifferentiableAt ℝ p x := (hp.comp hz).differentiable (by simp) x
  have df : DifferentiableAt ℝ f x := (hf.comp hz).differentiable (by simp) x
  have hd : HasFDerivAt (residual_q H J i ν t)
      (fderiv ℝ p x + residual_coeff J i • fderiv ℝ f x) x :=
    dp.hasFDerivAt.add (df.hasFDerivAt.const_mul (residual_coeff J i))
  have ep : fderiv ℝ p x = a • fderiv ℝ (H.P s) (residual_y J i t x) :=
    residual_affine hp a b x
  have ef : fderiv ℝ f x = a • fderiv ℝ (H.F s) (residual_y J i t x) :=
    residual_affine hf a b x
  have ec : residual_coeff J i * a = 2 * residual_rate J i :=
    residual_coeff_cancel J i
  ext k
  rw [gradient_apply, hd.fderiv, ep, ef, smul_smul, ec]
  change (a • fderiv ℝ (H.P s) (residual_y J i t x)
      + (2 * residual_rate J i) • fderiv ℝ (H.F s) (residual_y J i t x)) (basisVec k)
    = (a • gradient (H.P s) (residual_y J i t x)
      + (2 * residual_rate J i) • gradient (H.F s) (residual_y J i t x)) k
  simp only [residual_add_apply, residual_smul_apply, PiLp.add_apply,
    PiLp.smul_apply, gradient_apply]

private lemma residual_diagonal (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_V g J i ν t) x (residual_V g J i ν t x)
      + (2 * residual_rate J i) • perp (residual_V g J i ν t x)
      = -gradient (residual_q H J i ν t) x := by
  let s := residual_s i ν t
  let y := residual_y J i t x
  have hs : 0 < s := residual_s_pos i hν ht
  have h1 : fderiv ℝ (heatVortex g s) y (residual_V g J i ν t x) =
      -gradient (H.P s) y := H.diagonal s hs y
  have h2 : perp (residual_V g J i ν t x) = -gradient (H.F s) y := by
    change perp (heatVortex g s y) = _
    rw [H.stream s hs y, perp_perp]
  rw [residual_DV H J i hν ht, residual_smul_apply,
    residual_grad_q H J i hν ht]
  change ((9 : ℝ) ^ i)⁻¹ • fderiv ℝ (heatVortex g s) y (residual_V g J i ν t x)
      + (2 * residual_rate J i) • perp (residual_V g J i ν t x)
      = -(((9 : ℝ) ^ i)⁻¹ • gradient (H.P s) y
        + (2 * residual_rate J i) • gradient (H.F s) y)
  rw [h1, h2, smul_neg, smul_neg, neg_add]

private lemma residual_pair_identity (H : residual_data g) (J i j : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (residual_V g J i ν t) x (residual_V g J j ν t x)
      + fderiv ℝ (residual_V g J j ν t) x (residual_V g J i ν t x)
    = fderiv ℝ (residual_V g J i ν t) x
        (((9 : ℝ) ^ j)⁻¹ • perp (centre J i t - centre J j t))
      + (2 * ((9 : ℝ) ^ j)⁻¹) • perp (residual_V g J i ν t x)
      + residual_pair g J i j ν t x := by
  have he : residual_R g J j ν t x =
      residual_V g J j ν t x - ((9 : ℝ) ^ j)⁻¹ •
        (perp (x - centre J i t) + perp (centre J i t - centre J j t)) := by
    unfold residual_R residual_y
    rw [perp_smul, ← perp_add]
    congr 3
    abel
  have hs := residual_swirl_V H J i hν ht x
  unfold residual_pair
  rw [residual_DR_sub H J j hν ht, residual_sub_apply,
    residual_smul_apply, perpL_apply, he]
  simp only [map_sub, map_smul, map_add, hs]
  module

/-- The lower triangle of a double sum is the upper triangle after interchanging the
indices. -/
private lemma residual_split (J : ℕ) (f : ℕ → ℕ → Plane) :
    (∑ i ∈ Finset.Icc 1 J, ∑ j ∈ Finset.Icc 1 J, f i j)
      = ∑ i ∈ Finset.Icc 1 J,
        (f i i + ∑ j ∈ Finset.Ioc i J, (f i j + f j i)) := by
  have hrow : ∀ i ∈ Finset.Icc 1 J, (∑ j ∈ Finset.Icc 1 J, f i j)
      = (f i i + ∑ j ∈ Finset.Ico 1 i, f i j) + ∑ j ∈ Finset.Ioc i J, f i j := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hset : Finset.Icc 1 J =
        ({i} ∪ Finset.Ico 1 i) ∪ Finset.Ioc i J := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hd1 : Disjoint ({i} : Finset ℕ) (Finset.Ico 1 i) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_singleton] at hj
      rw [Finset.mem_Ico] at hj'
      omega
    have hd2 : Disjoint ({i} ∪ Finset.Ico 1 i) (Finset.Ioc i J) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj
      rw [Finset.mem_Ioc] at hj'
      omega
    rw [hset, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hlow : (∑ i ∈ Finset.Icc 1 J, ∑ j ∈ Finset.Ico 1 i, f i j)
      = ∑ j ∈ Finset.Icc 1 J, ∑ i ∈ Finset.Ioc j J, f i j := by
    rw [Finset.sum_comm' (s' := fun j => Finset.Ioc j J) (t' := Finset.Icc 1 J)
      (fun i j => by
        simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc]
        omega)]
  rw [Finset.sum_congr rfl hrow]
  simp only [Finset.sum_add_distrib]
  rw [hlow]
  abel

private lemma residual_flow_D (H : residual_data g) (J : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (approxFlow g J ν t) x =
      ∑ i ∈ Finset.Icc 1 J, fderiv ℝ (residual_V g J i ν t) x :=
  residual_fderiv_sum (Finset.Icc 1 J) (fun i => residual_V g J i ν t)
    (fun i => residual_slice (residual_smooth_V H J i hν) ht) x

private lemma residual_transport (H : residual_data g) (J : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    fderiv ℝ (approxFlow g J ν t) x (approxFlow g J ν t x)
      = (∑ i ∈ Finset.Icc 1 J,
          fderiv ℝ (residual_V g J i ν t) x (residual_move J i t))
        - gradient (residual_pa H J ν t) x + residual_E g J ν t x := by
  let v : ℕ → Plane := fun i => residual_V g J i ν t x
  let L : ℕ → Plane →L[ℝ] Plane := fun i => fderiv ℝ (residual_V g J i ν t) x
  let q : ℕ → Plane := fun i => gradient (residual_q H J i ν t) x
  let e : ℕ → ℕ → Plane := fun i j => residual_pair g J i j ν t x
  have hdiag : ∀ i, L i (v i) + (2 * residual_rate J i) • perp (v i) = -q i :=
    fun i => residual_diagonal H J i hν ht x
  have hpair : ∀ i j, L i (v j) + L j (v i)
      = L i (((9 : ℝ) ^ j)⁻¹ • perp (centre J i t - centre J j t))
        + (2 * ((9 : ℝ) ^ j)⁻¹) • perp (v i) + e i j :=
    fun i j => residual_pair_identity H J i j hν ht x
  have hrow : ∀ i, L i (v i) + (∑ j ∈ Finset.Ioc i J, (L i (v j) + L j (v i)))
      = L i (residual_move J i t) - q i + ∑ j ∈ Finset.Ioc i J, e i j := by
    intro i
    simp_rw [hpair i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum,
      ← Finset.sum_smul, ← Finset.mul_sum]
    change L i (v i) + (L i (residual_move J i t)
        + (2 * residual_rate J i) • perp (v i) + ∑ j ∈ Finset.Ioc i J, e i j)
      = L i (residual_move J i t) - q i + ∑ j ∈ Finset.Ioc i J, e i j
    rw [sub_eq_add_neg, ← hdiag i]
    abel
  have hgrad : gradient (residual_pa H J ν t) x = ∑ i ∈ Finset.Icc 1 J, q i :=
    residual_gradient_sum (Finset.Icc 1 J) (fun i => residual_q H J i ν t)
      (fun i => residual_slice (residual_smooth_q H J i hν) ht) x
  rw [residual_flow_D H J hν ht, hgrad]
  change (∑ i ∈ Finset.Icc 1 J, L i) (∑ j ∈ Finset.Icc 1 J, v j)
    = (∑ i ∈ Finset.Icc 1 J, L i (residual_move J i t))
      - (∑ i ∈ Finset.Icc 1 J, q i)
      + ∑ i ∈ Finset.Icc 1 J, ∑ j ∈ Finset.Ioc i J, e i j
  rw [residual_sum_apply]
  have hexpand : ∀ i, L i (∑ j ∈ Finset.Icc 1 J, v j)
      = ∑ j ∈ Finset.Icc 1 J, L i (v j) := fun i => map_sum (L i) v _
  simp_rw [hexpand]
  rw [residual_split J (fun i j => L i (v j))]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma residual_momentum (H : residual_data g) (J : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    deriv (fun s => approxFlow g J ν s x) t
        + fderiv ℝ (approxFlow g J ν t) x (approxFlow g J ν t x)
      = ν • Δ (approxFlow g J ν t) x - gradient (residual_pa H J ν t) x
        + residual_E g J ν t x := by
  have hd : HasDerivAt (fun r => approxFlow g J ν r x)
      (∑ i ∈ Finset.Icc 1 J,
        (ν • Δ (residual_V g J i ν t) x -
          fderiv ℝ (residual_V g J i ν t) x (residual_move J i t))) t :=
    residual_deriv_sum (Finset.Icc 1 J)
      (fun i r => residual_V g J i ν r x)
      (fun i => ν • Δ (residual_V g J i ν t) x -
        fderiv ℝ (residual_V g J i ν t) x (residual_move J i t)) t
      (fun i _ => residual_dt_V H J i hν ht x)
  have hlap : Δ (approxFlow g J ν t) x =
      ∑ i ∈ Finset.Icc 1 J, Δ (residual_V g J i ν t) x :=
    residual_laplacian_sum (Finset.Icc 1 J) (fun i => residual_V g J i ν t)
      (fun i => residual_slice (residual_smooth_V H J i hν) ht) x
  rw [hd.deriv, Finset.sum_sub_distrib, ← Finset.smul_sum, hlap,
    residual_transport H J hν ht]
  abel

private lemma residual_div_flow (H : residual_data g) (J : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    divergence (approxFlow g J ν t) x = 0 := by
  have h : divergence (approxFlow g J ν t) x =
      ∑ i ∈ Finset.Icc 1 J, divergence (residual_V g J i ν t) x :=
    residual_divergence_sum (Finset.Icc 1 J) (fun i => residual_V g J i ν t)
      (fun i => residual_slice (residual_smooth_V H J i hν) ht) x
  rw [h]
  exact Finset.sum_eq_zero fun i _ => residual_div_V H J i hν ht x

/-! ### Basic bounds on the rescaled fields -/

private lemma residual_scale_norm_le (i : ℕ) (L : Plane →L[ℝ] Plane) :
    ‖((9 : ℝ) ^ i)⁻¹ • L‖ ≤ ‖L‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

private lemma residual_bounded_V (H : residual_data g) (J i : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    ‖residual_V g J i ν t x‖ ≤ 2 ∧ ‖fderiv ℝ (residual_V g J i ν t) x‖ ≤ H.C := by
  have hb := H.bounded _ (residual_s_pos i hν ht) (residual_y J i t x)
  refine ⟨hb.1, ?_⟩
  rw [residual_DV H J i hν ht]
  exact (residual_scale_norm_le i _).trans hb.2

private lemma residual_flow_bound (H : residual_data g) (J : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    ‖fderiv ℝ (approxFlow g J ν t) x‖ ≤ H.C := by
  rw [residual_flow_D H J hν ht]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ‖fderiv ℝ (residual_V g J i ν t) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ((9 : ℝ) ^ i)⁻¹ * H.C := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [residual_DV H J i hν ht, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (H.bounded _ (residual_s_pos i hν ht) (residual_y J i t x)).2 (by positivity)
    _ = (∑ i ∈ Finset.Icc 1 J, ((9 : ℝ) ^ i)⁻¹) * H.C := by rw [Finset.sum_mul]
    _ ≤ H.C := mul_le_of_le_one_left H.hC.le (residual_sum_inv J)

private lemma residual_norm_y (J i : ℕ) (t : ℝ) (x : Plane) :
    ‖residual_y J i t x‖ = ‖x - centre J i t‖ / 9 ^ i := by
  unfold residual_y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

private lemma residual_dist_compare {J i j : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    (t : ℝ) (x : Plane) :
    ‖x - centre J j t‖ ≤ ‖x - centre J i t‖ + 9 / 8 * 9 ^ j := by
  calc
    ‖x - centre J j t‖ =
        ‖(x - centre J i t) + (centre J i t - centre J j t)‖ := by congr 1; abel
    _ ≤ ‖x - centre J i t‖ + ‖centre J i t - centre J j t‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (norm_centre_sub_le hij hj t)

private lemma residual_y_compare {J i j : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    (t : ℝ) (x : Plane) :
    ‖residual_y J j t x‖ ≤ ‖residual_y J i t x‖ + 2 := by
  rw [residual_norm_y, residual_norm_y]
  have h9 : (9 : ℝ) ^ i ≤ 9 ^ j := pow_le_pow_right₀ (by norm_num) hij
  calc
    _ ≤ (‖x - centre J i t‖ + 9 / 8 * 9 ^ j) / 9 ^ j :=
      div_le_div_of_nonneg_right (residual_dist_compare hij hj t x) (by positivity)
    _ = ‖x - centre J i t‖ / 9 ^ j + 9 / 8 := by
      rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h9) (by norm_num)

private lemma residual_origin_compare {J i : ℕ} (hi : i ≤ J) (t : ℝ) (x : Plane) :
    ‖x‖ / 9 ^ J ≤ ‖residual_y J i t x‖ + 2 := by
  have h := residual_y_compare hi (le_refl J) t x
  rw [residual_norm_y J J, centre_self, sub_zero] at h
  exact h

private lemma residual_separated {J i j : ℕ} (hij : i < j) (hj : j ≤ J)
    {t : ℝ} {x : Plane} (hx : 7 / 5 < ‖residual_y J j t x‖) :
    11 / 5 ≤ ‖residual_y J i t x‖ := by
  have h9 : (9 : ℝ) * 9 ^ i ≤ 9 ^ j := by
    calc
      (9 : ℝ) * 9 ^ i = 9 ^ (i + 1) := by ring
      _ ≤ 9 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have hdist := residual_dist_compare hij.le hj t x
  rw [residual_norm_y, lt_div_iff₀ (by positivity)] at hx
  rw [residual_norm_y, le_div_iff₀ (by positivity)]
  have hp : 0 < (9 : ℝ) ^ i := by positivity
  linarith

/-! ### Gaussian majorants

We use the common spatial weight `exp (-d (‖x‖ / 9^J)^2)` for all the levels. Outside
the core of level `j`, the tail of the smaller vortex supplies both this weight and a
further Gaussian in its own coordinates.
-/

private lemma residual_weight_compare (H : residual_data g) {w z b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 2 + H.C + H.A) (hz : z ≤ 25 * H.d - H.d * w ^ 2) :
    b * Real.exp z ≤ H.K * Real.exp (-H.d * w ^ 2) := by
  have he : Real.exp z ≤ Real.exp (25 * H.d) * Real.exp (-H.d * w ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc
    _ ≤ b * (Real.exp (25 * H.d) * Real.exp (-H.d * w ^ 2)) :=
      mul_le_mul_of_nonneg_left he hb
    _ = (b * Real.exp (25 * H.d)) * Real.exp (-H.d * w ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hb' (Real.exp_pos _).le).trans H.hweight)
      (Real.exp_pos _).le

private lemma residual_far_exp (H : residual_data g) {s U r w : ℝ}
    (hs : 0 < s) (hsU : s ≤ U) (hU : U ≤ 1)
    (hr : 11 / 5 ≤ r) (hw : 0 ≤ w) (hwr : w ≤ r + 2) :
    Real.exp (-H.c * r ^ 2 / s) ≤
      Real.exp (-H.d * w ^ 2) * Real.exp (-H.d / U - H.d * r ^ 2) := by
  have hd := H.hd
  have hU0 : 0 < U := lt_of_lt_of_le hs hsU
  have hs1 : s ≤ 1 := hsU.trans hU
  have hr1 : 1 ≤ r ^ 2 := by nlinarith
  have hw2 : w ^ 2 ≤ (2 * r) ^ 2 :=
    pow_le_pow_left₀ hw (by linarith) 2
  have h1 : H.d / U ≤ H.d / s := div_le_div_of_nonneg_left hd.le hs hsU
  have h2 : H.d * w ^ 2 + H.d * r ^ 2 ≤ 5 * H.d * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw2 hd.le]
  have h3 : 5 * H.d * r ^ 2 ≤ 5 * H.d * r ^ 2 / s := by
    rw [le_div_iff₀ hs]
    exact mul_le_of_le_one_right (by positivity) hs1
  have h4 : H.d / s + 5 * H.d * r ^ 2 / s ≤ H.c * r ^ 2 / s := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h5 := mul_le_mul_of_nonneg_right H.hdc (sq_nonneg r)
    have h6 := mul_le_mul_of_nonneg_left hr1 hd.le
    nlinarith [mul_nonneg hd.le (sq_nonneg r)]
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [neg_mul, neg_div, neg_mul, neg_div]
  linarith

private lemma residual_tail_V (H : residual_data g) {J i : ℕ} (hi : i ≤ J)
    {ν t U : ℝ} (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1)
    (x : Plane) (hr : 11 / 5 ≤ ‖residual_y J i t x‖) :
    let M := H.K * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2)
      * Real.exp (-H.d / U - H.d * ‖residual_y J i t x‖ ^ 2)
    ‖residual_V g J i ν t x‖ ≤ M ∧ ‖fderiv ℝ (residual_V g J i ν t) x‖ ≤ M := by
  let s := residual_s i ν t
  let y := residual_y J i t x
  let w : ℝ := ‖x‖ / 9 ^ J
  have hs : 0 < s := residual_s_pos i hν ht
  have hsU : s ≤ U := residual_s_le i hν ht htU
  have hsm : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, hsU.trans hU⟩
  have hb := H.tail s hsm y hr
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwr : w ≤ ‖y‖ + 2 := residual_origin_compare hi t x
  have he := residual_far_exp H hs hsU hU hr hw hwr
  have hm : H.C * Real.exp (-H.c * ‖y‖ ^ 2 / s) ≤
      H.K * Real.exp (-H.d * w ^ 2) * Real.exp (-H.d / U - H.d * ‖y‖ ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul (residual_C_le H) he (Real.exp_pos _).le H.hK.le
  refine ⟨hb.1.trans hm, ?_⟩
  rw [residual_DV H J i hν ht]
  exact (residual_scale_norm_le i _).trans (hb.2.trans hm)

private lemma residual_weighted_V (H : residual_data g) {J i : ℕ} (hi : i ≤ J)
    {ν t U : ℝ} (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1)
    (x : Plane) :
    let M := H.K * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2)
    ‖residual_V g J i ν t x‖ ≤ M ∧ ‖fderiv ℝ (residual_V g J i ν t) x‖ ≤ M := by
  let w : ℝ := ‖x‖ / 9 ^ J
  let r : ℝ := ‖residual_y J i t x‖
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwr : w ≤ r + 2 := residual_origin_compare hi t x
  have hK := H.hK
  have hd := H.hd
  have hC := H.hC
  have hA := H.hA
  rcases le_or_gt (11 / 5 : ℝ) r with hr | hr
  · obtain ⟨h1, h2⟩ := residual_tail_V H hi hν ht htU hU x hr
    have hU0 : 0 < U := lt_of_lt_of_le (mul_pos hν ht) htU
    have he : Real.exp (-H.d / U - H.d * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1' : 0 ≤ H.d / U := by positivity
      have h2' : 0 ≤ H.d * r ^ 2 := by positivity
      rw [neg_div]
      linarith
    have hm : H.K * Real.exp (-H.d * w ^ 2) *
        Real.exp (-H.d / U - H.d * r ^ 2) ≤ H.K * Real.exp (-H.d * w ^ 2) :=
      mul_le_of_le_one_right (by positivity) he
    exact ⟨h1.trans hm, h2.trans hm⟩
  · have hw5 : w ≤ 5 := by linarith
    have hw2 : w ^ 2 ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ hw hw5 2
    have hz : 0 ≤ 25 * H.d - H.d * w ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hw2 hd.le]
    have hm : 2 + H.C ≤ H.K * Real.exp (-H.d * w ^ 2) := by
      have h := residual_weight_compare H (w := w) (z := 0) (b := 2 + H.C)
        (by positivity) (by linarith) hz
      rwa [Real.exp_zero, mul_one] at h
    obtain ⟨h1, h2⟩ := residual_bounded_V H J i hν ht x
    exact ⟨h1.trans ((show (2 : ℝ) ≤ 2 + H.C by linarith).trans hm),
      h2.trans ((show H.C ≤ 2 + H.C by linarith).trans hm)⟩

private lemma residual_weighted_q (H : residual_data g) {J i : ℕ} (hi : i ≤ J)
    {ν t U : ℝ} (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1)
    (x : Plane) :
    ‖residual_q H J i ν t x‖ ≤ 2 * H.K * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2) := by
  let s := residual_s i ν t
  let y := residual_y J i t x
  let w : ℝ := ‖x‖ / 9 ^ J
  have hs : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨residual_s_pos i hν ht, (residual_s_le i hν ht htU).trans hU⟩
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwr : w ≤ ‖y‖ + 2 := residual_origin_compare hi t x
  have hw2 : w ^ 2 ≤ (‖y‖ + 2) ^ 2 := pow_le_pow_left₀ hw hwr 2
  have h3 : w ^ 2 ≤ 2 * ‖y‖ ^ 2 + 8 := by nlinarith [sq_nonneg (‖y‖ - 2)]
  have hd := H.hd
  have hC := H.hC
  have hz : -H.a * ‖y‖ ^ 2 ≤ 25 * H.d - H.d * w ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_left h3 hd.le
    have h5 := mul_le_mul_of_nonneg_right H.hda (sq_nonneg ‖y‖)
    nlinarith [mul_nonneg hd.le (sq_nonneg ‖y‖)]
  have hm : H.A * Real.exp (-H.a * ‖y‖ ^ 2) ≤ H.K * Real.exp (-H.d * w ^ 2) :=
    residual_weight_compare H H.hA.le (by linarith) hz
  obtain ⟨hf, hp⟩ := H.potentials s hs y
  obtain ⟨hb0, hb1⟩ := residual_coeff_bounds J i
  have hF : |residual_coeff J i * H.F s y| ≤ H.K * Real.exp (-H.d * w ^ 2) := by
    rw [abs_mul, abs_of_nonneg hb0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans (hf.trans hm)
  change ‖H.P s y + residual_coeff J i * H.F s y‖ ≤
    2 * H.K * Real.exp (-H.d * w ^ 2)
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |H.P s y| + |residual_coeff J i * H.F s y| := abs_add_le _ _
    _ ≤ H.K * Real.exp (-H.d * w ^ 2) + H.K * Real.exp (-H.d * w ^ 2) :=
      add_le_add (hp.trans hm) hF
    _ = _ := by ring

/-! ### The two estimates for the error of a rigid rotation -/

private lemma residual_core_R (H : residual_data g) (J j : ℕ) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1)
    (x : Plane) (hx : ‖residual_y J j t x‖ ≤ 7 / 5) :
    ‖residual_R g J j ν t x‖ ≤ H.K * Real.exp (-H.d / U) ∧
      ‖fderiv ℝ (residual_R g J j ν t) x‖ ≤ H.K * Real.exp (-H.d / U) := by
  let s := residual_s j ν t
  have hs : 0 < s := residual_s_pos j hν ht
  have hsU : s ≤ U := residual_s_le j hν ht htU
  have hsm : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, hsU.trans hU⟩
  have hb := H.core s hsm (residual_y J j t x) hx
  have hd := H.hd
  have hdc : H.d ≤ H.c := by linarith [H.hdc]
  have he : Real.exp (-H.c / s) ≤ Real.exp (-H.d / U) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact (div_le_div_of_nonneg_left hd.le hs hsU).trans
      (div_le_div_of_nonneg_right hdc hs.le)
  have hm : H.C * Real.exp (-H.c / s) ≤ H.K * Real.exp (-H.d / U) :=
    mul_le_mul (residual_C_le H) he (Real.exp_pos _).le H.hK.le
  refine ⟨hb.1.trans hm, ?_⟩
  rw [residual_DR H J j hν ht]
  exact (residual_scale_norm_le j _).trans (hb.2.trans hm)

private lemma residual_growth_scalar (H : residual_data g) (r : ℝ) :
    4 + H.C + ‖perpL‖ + r ≤ H.K * Real.exp (H.d * r ^ 2) := by
  have hd := H.hd
  have hK := H.hK
  have hC := H.hC
  have hi : 0 < H.d⁻¹ := by positivity
  have hiK : H.d⁻¹ ≤ H.K := by linarith [H.hlarge, norm_nonneg perpL]
  have hr : r ≤ H.d⁻¹ + r ^ 2 := by
    have hone : 1 ≤ H.d⁻¹ := (one_le_inv₀ hd).2 H.hd_one
    nlinarith only [hone, sq_nonneg (r - 1 / 2)]
  calc
    _ ≤ (4 + H.C + ‖perpL‖ + H.d⁻¹) + H.d⁻¹ * (H.d * r ^ 2) := by
      rw [← mul_assoc H.d⁻¹, inv_mul_cancel₀ hd.ne', one_mul]
      linarith
    _ ≤ H.K + H.K * (H.d * r ^ 2) := add_le_add H.hlarge
      (mul_le_mul_of_nonneg_right hiK (by positivity))
    _ = H.K * (H.d * r ^ 2 + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hK.le

private lemma residual_growth_R (H : residual_data g) {J i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ J) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : Plane) :
    ‖residual_R g J j ν t x‖ ≤ H.K * Real.exp (H.d * ‖residual_y J i t x‖ ^ 2) ∧
      ‖fderiv ℝ (residual_R g J j ν t) x‖ ≤
        H.K * Real.exp (H.d * ‖residual_y J i t x‖ ^ 2) := by
  have hgeom := residual_y_compare hij hj t x
  obtain ⟨hv, hdv⟩ := residual_bounded_V H J j hν ht x
  have hm := residual_growth_scalar H ‖residual_y J i t x‖
  have hC := H.hC
  constructor
  · unfold residual_R
    refine (norm_sub_le _ _).trans ?_
    rw [norm_perp]
    linarith [norm_nonneg perpL]
  · rw [residual_DR_sub H J j hν ht]
    refine (norm_sub_le _ _).trans ?_
    have hp := residual_scale_norm_le j perpL
    linarith [norm_nonneg (residual_y J i t x)]

/-! ### The bound of a pair -/

private lemma residual_pair_norm (g : Cutoff) (J i j : ℕ) (ν t : ℝ) (x : Plane)
    {M N : ℝ}
    (hi : ‖residual_V g J i ν t x‖ ≤ M ∧ ‖fderiv ℝ (residual_V g J i ν t) x‖ ≤ M)
    (hj : ‖residual_R g J j ν t x‖ ≤ N ∧ ‖fderiv ℝ (residual_R g J j ν t) x‖ ≤ N) :
    ‖residual_pair g J i j ν t x‖ ≤ 2 * M * N := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hi.1
  have hN : 0 ≤ N := (norm_nonneg _).trans hj.1
  have h1 : ‖fderiv ℝ (residual_V g J i ν t) x (residual_R g J j ν t x)‖ ≤ M * N :=
    ((fderiv ℝ (residual_V g J i ν t) x).le_opNorm _).trans
      (mul_le_mul hi.2 hj.1 (norm_nonneg _) hM)
  have h2 : ‖fderiv ℝ (residual_R g J j ν t) x (residual_V g J i ν t x)‖ ≤ N * M :=
    ((fderiv ℝ (residual_R g J j ν t) x).le_opNorm _).trans
      (mul_le_mul hj.2 hi.1 (norm_nonneg _) hN)
  unfold residual_pair
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

private lemma residual_pair_bound (H : residual_data g) {J i j : ℕ}
    (hij : i < j) (hj : j ≤ J) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1) (x : Plane) :
    ‖residual_pair g J i j ν t x‖ ≤
      (2 * H.K ^ 2 * Real.exp (-H.d / U)) * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2) := by
  have hi : i ≤ J := hij.le.trans hj
  rcases le_or_gt ‖residual_y J j t x‖ (7 / 5) with hx | hx
  · have h1 := residual_weighted_V H hi hν ht htU hU x
    have h2 := residual_core_R H J j hν ht htU hU x hx
    refine (residual_pair_norm g J i j ν t x h1 h2).trans ?_
    exact le_of_eq (by ring)
  · have hr := residual_separated hij hj hx
    have h1 := residual_tail_V H hi hν ht htU hU x hr
    have h2 := residual_growth_R H hij.le hj hν ht x
    let r := ‖residual_y J i t x‖
    let w : ℝ := ‖x‖ / 9 ^ J
    calc
      _ ≤ 2 * (H.K * Real.exp (-H.d * w ^ 2)
            * Real.exp (-H.d / U - H.d * r ^ 2))
            * (H.K * Real.exp (H.d * r ^ 2)) :=
        residual_pair_norm g J i j ν t x h1 h2
      _ = 2 * H.K ^ 2 *
            (Real.exp (-H.d / U - H.d * r ^ 2) * Real.exp (H.d * r ^ 2))
            * Real.exp (-H.d * w ^ 2) := by ring
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]

/-! ### Gaussian integration -/

/-- A Gaussian of radius `R` has `L²` norm proportional to `R`. The normalization follows
directly from the normalization of the heat kernel. -/
private lemma residual_L2_gaussian {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : Continuous f) {M R d : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hd : 0 < d)
    (hb : ∀ x, ‖f x‖ ≤ M * Real.exp (-d * (‖x‖ / R) ^ 2)) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (M * R * Real.sqrt (Real.pi / (2 * d))) := by
  let s : ℝ := R ^ 2 / (8 * d)
  let N : ℝ := M * R * Real.sqrt (Real.pi / (2 * d))
  have hs : 0 < s := by dsimp [s]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hsq : N ^ 2 = M ^ 2 * (4 * Real.pi * s) := by
    dsimp [N, s]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  have he : ∀ x : Plane, -‖x‖ ^ 2 / (4 * s) =
      -d * (‖x‖ / R) ^ 2 + -d * (‖x‖ / R) ^ 2 := by
    intro x
    dsimp [s]
    field_simp
    <;> ring
  have hpoint : ∀ x, ‖f x‖ ^ 2 ≤ N ^ 2 * heatKernel s x := by
    intro x
    calc
      ‖f x‖ ^ 2 ≤ (M * Real.exp (-d * (‖x‖ / R) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      _ = N ^ 2 * heatKernel s x := by
        rw [hsq, heatKernel, he x, Real.exp_add, mul_pow M, pow_two (Real.exp _)]
        have hne : 4 * Real.pi * s ≠ 0 := by positivity
        rw [mul_assoc (M ^ 2) (4 * Real.pi * s), ← mul_assoc (4 * Real.pi * s),
          mul_inv_cancel₀ hne, one_mul]
  have hi : Integrable (fun x => N ^ 2 * heatKernel s x) volume :=
    (integrable_heatKernel hs).const_mul _
  have hc : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hi' : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine eLpNorm_two_le hf.aestronglyMeasurable hN hi' ?_
  calc
    (∫ x, ‖f x‖ ^ 2) ≤ ∫ x, N ^ 2 * heatKernel s x :=
      integral_mono hi' hi hpoint
    _ = N ^ 2 := by rw [integral_const_mul, integral_heatKernel hs, mul_one]

private lemma residual_sum_bound {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (f : ℕ → E) {J : ℕ} (hs : s.card ≤ J)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ (J : ℝ) * M := by
  calc
    _ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hf
    _ = (s.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hM

private lemma residual_card_Icc (J : ℕ) : (Finset.Icc 1 J).card ≤ J := by
  rw [Nat.card_Icc]
  omega

private lemma residual_card_Ioc (i J : ℕ) : (Finset.Ioc i J).card ≤ J := by
  rw [Nat.card_Ioc]
  omega

private lemma residual_flow_gaussian (H : residual_data g) (J : ℕ) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1) (x : Plane) :
    ‖approxFlow g J ν t x‖ ≤
      ((J : ℝ) * (2 * H.K)) * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2) := by
  have hK := H.hK
  let W := Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2)
  have hW : 0 < W := Real.exp_pos _
  change ‖∑ i ∈ Finset.Icc 1 J, residual_V g J i ν t x‖ ≤
    ((J : ℝ) * (2 * H.K)) * W
  rw [mul_assoc (J : ℝ)]
  refine residual_sum_bound (Finset.Icc 1 J) (fun i => residual_V g J i ν t x)
    (residual_card_Icc J) (by positivity) ?_
  intro i hi
  have hiJ := (Finset.mem_Icc.1 hi).2
  have hb := (residual_weighted_V H hiJ hν ht htU hU x).1
  refine hb.trans ?_
  change H.K * W ≤ 2 * H.K * W
  exact mul_le_mul_of_nonneg_right (by linarith) hW.le

private lemma residual_pa_gaussian (H : residual_data g) (J : ℕ) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1) (x : Plane) :
    ‖residual_pa H J ν t x‖ ≤
      ((J : ℝ) * (2 * H.K)) * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2) := by
  have hK := H.hK
  unfold residual_pa
  rw [mul_assoc (J : ℝ)]
  refine residual_sum_bound (Finset.Icc 1 J) (fun i => residual_q H J i ν t x)
    (residual_card_Icc J) (by positivity) ?_
  intro i hi
  exact residual_weighted_q H (Finset.mem_Icc.1 hi).2 hν ht htU hU x

private lemma residual_E_gaussian (H : residual_data g) (J : ℕ) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1) (x : Plane) :
    ‖residual_E g J ν t x‖ ≤
      ((J : ℝ) ^ 2 * (2 * H.K ^ 2 * Real.exp (-H.d / U)))
        * Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2) := by
  let M := 2 * H.K ^ 2 * Real.exp (-H.d / U)
  let W := Real.exp (-H.d * (‖x‖ / 9 ^ J) ^ 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hrow : ∀ i, ‖∑ j ∈ Finset.Ioc i J, residual_pair g J i j ν t x‖ ≤
      (J : ℝ) * (M * W) := by
    intro i
    refine residual_sum_bound (Finset.Ioc i J) (fun j => residual_pair g J i j ν t x)
      (residual_card_Ioc i J) (mul_nonneg hM hW) ?_
    intro j hj
    rw [Finset.mem_Ioc] at hj
    exact residual_pair_bound H hj.1 hj.2 hν ht htU hU x
  unfold residual_E
  calc
    _ ≤ (J : ℝ) * ((J : ℝ) * (M * W)) :=
      residual_sum_bound (Finset.Icc 1 J)
        (fun i => ∑ j ∈ Finset.Ioc i J, residual_pair g J i j ν t x)
        (residual_card_Icc J) (by positivity) (fun i _ => hrow i)
    _ = ((J : ℝ) ^ 2 * M) * W := by ring

private lemma residual_J_le_pow (J : ℕ) : (J : ℝ) + 1 ≤ 9 ^ J := by
  induction J with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith

private lemma residual_pow_le_time (J : ℕ) : (9 : ℝ) ^ J ≤ alignTime J + 1 := by
  unfold alignTime
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ (9 : ℝ) ^ J by positivity)
  linarith

private lemma residual_count_le (J : ℕ) :
    (J : ℝ) ^ 2 * 9 ^ J ≤ (alignTime J + 1) ^ 3 := by
  have hR := residual_pow_le_time J
  have hJ : (J : ℝ) ≤ alignTime J + 1 := by linarith [residual_J_le_pow J]
  have hT : 0 ≤ alignTime J + 1 := (by positivity : (0 : ℝ) ≤ 9 ^ J).trans hR
  calc
    _ ≤ (alignTime J + 1) ^ 2 * (alignTime J + 1) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hJ 2) hR (by positivity) (sq_nonneg _)
    _ = _ := by ring

private lemma residual_E_L2 (H : residual_data g) (J : ℕ) {ν t U : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (htU : ν * t ≤ U) (hU : U ≤ 1) :
    eLpNorm (residual_E g J ν t) 2 volume ≤
      ENNReal.ofReal ((2 * H.K ^ 2 * Real.sqrt (Real.pi / (2 * H.d)))
        * (alignTime J + 1) ^ 3 * Real.exp (-H.d / U)) := by
  have hc := (residual_slice (residual_smooth_E H J hν) ht).continuous
  have hd := H.hd
  have hR : 0 < (9 : ℝ) ^ J := by positivity
  have hM : 0 ≤ (J : ℝ) ^ 2 * (2 * H.K ^ 2 * Real.exp (-H.d / U)) := by positivity
  have h := residual_L2_gaussian hc hM hR hd
    (residual_E_gaussian H J hν ht htU hU)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = ((J : ℝ) ^ 2 * 9 ^ J) *
        (2 * H.K ^ 2 * Real.sqrt (Real.pi / (2 * H.d)) * Real.exp (-H.d / U)) := by ring
    _ ≤ (alignTime J + 1) ^ 3 *
        (2 * H.K ^ 2 * Real.sqrt (Real.pi / (2 * H.d)) * Real.exp (-H.d / U)) :=
      mul_le_mul_of_nonneg_right (residual_count_le J) (by positivity)
    _ = _ := by ring

/-- `u^a` solves the Navier--Stokes equations up to an error that is exponentially small in `L²`. -/
theorem exists_residual (g : Cutoff) :
    ∃ (c C C₀ : ℝ) (k : ℕ), 0 < c ∧ 0 < C ∧ 0 < C₀ ∧ ∀ (J : ℕ) (ν : ℝ), 1 ≤ J → 0 < ν →
      ν * (alignTime J + 1) ≤ 1 →
      ∃ (pa : ℝ → Plane → ℝ) (E : ℝ → Plane → Plane) (B : ℝ),
        ContDiffOn ℝ ∞ (fun z : ℝ × Plane => approxFlow g J ν z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × Plane => pa z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × Plane => E z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ t ∈ Ioc 0 (alignTime J + 1),
          (∀ x, deriv (fun s => approxFlow g J ν s x) t
              + fderiv ℝ (approxFlow g J ν t) x (approxFlow g J ν t x)
            = ν • Δ (approxFlow g J ν t) x - gradient (pa t) x + E t x) ∧
          (∀ x, divergence (approxFlow g J ν t) x = 0) ∧
          (∀ x, ‖fderiv ℝ (approxFlow g J ν t) x‖ ≤ C₀) ∧
          eLpNorm (approxFlow g J ν t) 2 volume ≤ ENNReal.ofReal B ∧
          eLpNorm (pa t) 2 volume ≤ ENNReal.ofReal B ∧
          eLpNorm (E t) 2 volume ≤ ENNReal.ofReal
            (C * (alignTime J + 1) ^ k * Real.exp (-c / (ν * (alignTime J + 1)))) := by
  obtain ⟨H⟩ := residual_get_data g
  have hd := H.hd
  have hK := H.hK
  refine ⟨H.d, 2 * H.K ^ 2 * Real.sqrt (Real.pi / (2 * H.d)), H.C, 3,
    hd, by positivity, H.hC, ?_⟩
  intro J ν _hJ hν hνT
  let B : ℝ := ((J : ℝ) * (2 * H.K)) * 9 ^ J * Real.sqrt (Real.pi / (2 * H.d))
  have hu := residual_smooth_flow H J hν
  have hp := residual_smooth_pa H J hν
  have he := residual_smooth_E H J hν
  refine ⟨residual_pa H J ν, residual_E g J ν, B, hu, hp, he, ?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  have htU : ν * t ≤ ν * (alignTime J + 1) :=
    mul_le_mul_of_nonneg_left ht.2 hν.le
  have hM : 0 ≤ (J : ℝ) * (2 * H.K) := by positivity
  have hR : 0 < (9 : ℝ) ^ J := by positivity
  refine ⟨residual_momentum H J hν ht0, residual_div_flow H J hν ht0,
    residual_flow_bound H J hν ht0, ?_, ?_, ?_⟩
  · exact residual_L2_gaussian (residual_slice hu ht0).continuous hM hR hd
      (residual_flow_gaussian H J hν ht0 htU hνT)
  · exact residual_L2_gaussian (residual_slice hp ht0).continuous hM hR hd
      (residual_pa_gaussian H J hν ht0 htU hνT)
  · exact residual_E_L2 H J hν ht0 htU hνT

/-! ### Comparison with the Euler flow -/

private lemma residual_vortex_unit (g : Cutoff) (i : ℕ) (y : Plane) :
    vortex g i y = scaledVortex g 1 1 (((9 : ℝ) ^ i)⁻¹ • y) := by
  rw [vortex_eq_scaledVortex, scaledVortex_eq_unit g _ (by positivity),
    inv_mul_cancel₀ (by positivity), one_smul]

private lemma residual_sqrt_s (i : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    Real.sqrt (residual_s i ν t) = ((9 : ℝ) ^ i)⁻¹ * Real.sqrt (ν * t) := by
  unfold residual_s
  rw [residual_pow81, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
    div_eq_inv_mul]

/-- The approximate solution stays close to the Euler solution. -/
theorem exists_approxFlow_sub_le (g : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (ν t : ℝ), 0 < ν → 0 < t → ∀ x,
      ‖approxFlow g J ν t x - nestedFlow g J t x‖ ≤ C * Real.sqrt (ν * t) := by
  obtain ⟨c, C, -, hC, -, -, -, hclose⟩ := exists_heatVortex_bounds g
  refine ⟨C, hC, ?_⟩
  intro J ν t hν ht x
  have hterm : ∀ i,
      ‖residual_V g J i ν t x - vortex g i (x - centre J i t)‖ ≤
        ((9 : ℝ) ^ i)⁻¹ * (C * Real.sqrt (ν * t)) := by
    intro i
    rw [residual_vortex_unit]
    have h := hclose _ (residual_s_pos i hν ht) (residual_y J i t x)
    rw [residual_sqrt_s i hν ht] at h
    refine h.trans ?_
    exact le_of_eq (by ring)
  change ‖(∑ i ∈ Finset.Icc 1 J, residual_V g J i ν t x)
    - (∑ i ∈ Finset.Icc 1 J, vortex g i (x - centre J i t))‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 J,
        ‖residual_V g J i ν t x - vortex g i (x - centre J i t)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ((9 : ℝ) ^ i)⁻¹ * (C * Real.sqrt (ν * t)) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i ∈ Finset.Icc 1 J, ((9 : ℝ) ^ i)⁻¹) * (C * Real.sqrt (ν * t)) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (residual_sum_inv J)

end NestedVortices
