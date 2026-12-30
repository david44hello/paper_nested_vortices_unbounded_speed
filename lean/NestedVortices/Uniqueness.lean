-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessPressure
public import NestedVortices.UniquenessSpace
public import NestedVortices.UniquenessTime

/-!
# Lemma 4.1: uniqueness for the Euler equations with bounded velocity and vorticity
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

private def uniqueness_energy (d : Plane → Plane) (z : Plane) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball z r, ‖d x‖ ^ 2

private lemma uniqueness_ball_const (z : Plane) (r c : ℝ) :
    IntegrableOn (fun _ : Plane => c) (Metric.ball z r) volume := by
  have hfin : volume (Metric.ball z r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall z r).measure_lt_top
  exact integrableOn_const hfin.ne

private lemma uniqueness_ball_integrable {d : Plane → Plane} {M : ℝ}
    (hd : AEStronglyMeasurable d volume) (hb : ∀ᵐ x, ‖d x‖ ≤ M)
    (z : Plane) (r : ℝ) :
    IntegrableOn (fun x => ‖d x‖ ^ 2) (Metric.ball z r) volume := by
  have hm : AEStronglyMeasurable (fun x => ‖d x‖ ^ 2) volume := hd.norm.pow 2
  refine Integrable.mono' (uniqueness_ball_const z r (M ^ 2)) hm.restrict ?_
  filter_upwards [ae_restrict_of_ae hb] with x hx
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma uniqueness_ball_volume (z : Plane) (r : ℝ) :
    volume (Metric.ball z r) = volume (Metric.ball (0 : Plane) r) := by
  have hmove :
      (fun x : Plane => -z + x) ⁻¹' Metric.ball (0 : Plane) r = Metric.ball z r := by
    ext x
    change dist (-z + x) 0 < r ↔ dist x z < r
    rw [dist_zero_right, dist_eq_norm, sub_eq_add_neg, add_comm (-z)]
  rw [← hmove]
  exact (measurePreserving_add_left (volume : Measure Plane) (-z)).measure_preimage
    measurableSet_ball.nullMeasurableSet

private lemma uniqueness_energy_bound {d : Plane → Plane} {M : ℝ}
    (hd : AEStronglyMeasurable d volume) (hb : ∀ᵐ x, ‖d x‖ ≤ M)
    (z : Plane) (r : ℝ) :
    uniqueness_energy d z r ≤
      (volume (Metric.ball (0 : Plane) r)).toReal * M ^ 2 := by
  unfold uniqueness_energy
  calc
    _ ≤ ∫ _x in Metric.ball z r, M ^ 2 := by
      refine integral_mono_ae (uniqueness_ball_integrable hd hb z r)
        (uniqueness_ball_const z r (M ^ 2)) ?_
      filter_upwards [ae_restrict_of_ae hb] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      change (volume (Metric.ball z r)).toReal * M ^ 2 = _
      rw [uniqueness_ball_volume]

private lemma uniqueness_dense (z : Plane) :
    ∃ n : ℕ, dist z (TopologicalSpace.denseSeq Plane n) < 1 / 2 := by
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane)
    z (1 / 2) (by norm_num)
  refine ⟨n, ?_⟩
  linarith [dist_comm z (TopologicalSpace.denseSeq Plane n)]

private lemma uniqueness_densify {d : Plane → Plane} {M B : ℝ}
    (hd : AEStronglyMeasurable d volume) (hb : ∀ᵐ x, ‖d x‖ ≤ M)
    (h : ∀ n : ℕ, uniqueness_energy d (TopologicalSpace.denseSeq Plane n) 1 ≤ B) :
    ∀ z : Plane, uniqueness_energy d z (1 / 2) ≤ B := by
  intro z
  obtain ⟨n, hn⟩ := uniqueness_dense z
  have hsub : Metric.ball z (1 / 2) ⊆ Metric.ball (TopologicalSpace.denseSeq Plane n) 1 := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x z (TopologicalSpace.denseSeq Plane n)]
  refine le_trans ?_ (h n)
  unfold uniqueness_energy
  exact setIntegral_mono_set
    (uniqueness_ball_integrable hd hb (TopologicalSpace.denseSeq Plane n) 1)
    (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun _ hx => hsub hx)

private lemma uniqueness_energy_zero {d : Plane → Plane} {M : ℝ}
    (hd : AEStronglyMeasurable d volume) (hb : ∀ᵐ x, ‖d x‖ ≤ M)
    (h : ∀ z : Plane, uniqueness_energy d z (1 / 2) ≤ 0) :
    ∀ᵐ x, d x = 0 := by
  have hz (n : ℕ) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∈ Metric.ball (TopologicalSpace.denseSeq Plane n) (1 / 2) → d x = 0 := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    have hi := uniqueness_ball_integrable hd hb (TopologicalSpace.denseSeq Plane n) (1 / 2)
    have he : (∫ x in Metric.ball (TopologicalSpace.denseSeq Plane n) (1 / 2), ‖d x‖ ^ 2) = 0 :=
      le_antisymm (h (TopologicalSpace.denseSeq Plane n)) (integral_nonneg fun x => sq_nonneg _)
    have he' := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => sq_nonneg ‖d x‖) hi).mp he
    filter_upwards [he'] with x hx
    change ‖d x‖ ^ 2 = 0 at hx
    simpa using hx
  filter_upwards [ae_all_iff.mpr hz] with x hx
  obtain ⟨n, hn⟩ := uniqueness_dense x
  exact hx n (Metric.mem_ball.mpr hn)

private lemma uniqueness_exp_integral {L K t : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    L * (∫ s in Ioc 0 t, K * Real.exp (2 * L * s)) ≤
      K / 2 * Real.exp (2 * L * t) := by
  have hder (x : ℝ) :
      HasDerivAt (fun s : ℝ => K / (2 * L) * Real.exp (2 * L * s))
        (K * Real.exp (2 * L * x)) x := by
    have hd : HasDerivAt (fun s : ℝ => 2 * L * s) (2 * L) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * L)
    convert hd.exp.const_mul (K / (2 * L)) using 1 <;> field_simp <;> ring
  have hi : IntervalIntegrable (fun s : ℝ => K * Real.exp (2 * L * s))
      volume 0 t :=
    (show Continuous (fun s : ℝ => K * Real.exp (2 * L * s)) by fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) hi]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have he :
      L * (K / (2 * L) * Real.exp (2 * L * t) - K / (2 * L)) =
        K / 2 * Real.exp (2 * L * t) - K / 2 := by
    field_simp
    <;> ring
  rw [he]
  exact sub_le_self _ (by positivity)

private lemma uniqueness_iteration
    {T K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (E : ℝ → Plane → ℝ)
    (hbase : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z, E t z ≤ K)
    (hstep : ∀ F : ℝ → ℝ, Continuous F → (∀ s, 0 ≤ F s) →
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z, E t z ≤ F t) →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z, E t z ≤ L * ∫ s in Ioc 0 t, F s) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z, E t z ≤ 0 := by
  have hiter (n : ℕ) :
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
        E t z ≤ K * (1 / 2 : ℝ) ^ n * Real.exp (2 * L * t) := by
    induction n with
    | zero =>
      filter_upwards [hbase, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      intro z
      have ht0 : 0 ≤ t := hmem.1.le
      rw [pow_zero, mul_one]
      exact (ht z).trans (le_mul_of_one_le_right hK
        (Real.one_le_exp_iff.mpr (by positivity)))
    | succ n ih =>
      have hnext := hstep
        (fun s => K * (1 / 2 : ℝ) ^ n * Real.exp (2 * L * s))
        (by fun_prop) (fun _ => by positivity) ih
      filter_upwards [hnext, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      intro z
      have ht0 : 0 ≤ t := hmem.1.le
      have hk : 0 ≤ K * (1 / 2 : ℝ) ^ n := by positivity
      refine (ht z).trans ((uniqueness_exp_integral hL hk ht0).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  filter_upwards [ae_all_iff.mpr hiter] with t ht
  intro z
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlim' :
      Tendsto (fun n : ℕ => K * (1 / 2 : ℝ) ^ n * Real.exp (2 * L * t))
        atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (hlim.const_mul K).mul_const (Real.exp (2 * L * t))
  exact ge_of_tendsto hlim' (Eventually.of_forall fun n => ht n z)

private lemma uniqueness_from_local_energy
    {T M L : ℝ} (hL : 0 < L) (d : ℝ → Plane → Plane)
    (hd : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      AEStronglyMeasurable (d t) volume ∧ ∀ᵐ x, ‖d t x‖ ≤ M)
    (hloc : ∀ F : ℝ → ℝ, Continuous F → (∀ s, 0 ≤ F s) →
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
        uniqueness_energy (d t) z (1 / 2) ≤ F t) →
      ∀ z, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        uniqueness_energy (d t) z 1 ≤ L * ∫ s in Ioc 0 t, F s) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x, d t x = 0 := by
  let K := (volume (Metric.ball (0 : Plane) (1 / 2))).toReal * M ^ 2
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hbase : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
      uniqueness_energy (d t) z (1 / 2) ≤ K := by
    filter_upwards [hd] with t ht
    exact fun z => uniqueness_energy_bound ht.1 ht.2 z (1 / 2)
  have hstep : ∀ F : ℝ → ℝ, Continuous F → (∀ s, 0 ≤ F s) →
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
        uniqueness_energy (d t) z (1 / 2) ≤ F t) →
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
        uniqueness_energy (d t) z (1 / 2) ≤ L * ∫ s in Ioc 0 t, F s := by
    intro F hF hF0 hbound
    have hcount (n : ℕ) := hloc F hF hF0 hbound (TopologicalSpace.denseSeq Plane n)
    filter_upwards [hd, ae_all_iff.mpr hcount] with t ht hcount'
    exact uniqueness_densify ht.1 ht.2 hcount'
  have hzero := uniqueness_iteration hK hL
    (fun t z => uniqueness_energy (d t) z (1 / 2)) hbase hstep
  filter_upwards [hd, hzero] with t ht hz
  exact uniqueness_energy_zero ht.1 ht.2 hz

/-- The local energies of the mollified field converge. -/
private lemma uniqueness_tendsto_energy {d : Plane → Plane} {B : ℝ}
    (hd : AEStronglyMeasurable d volume) (hb : ∀ᵐ x, ‖d x‖ ≤ B) {θ : Plane → ℝ}
    (hθ : Continuous θ) (hθc : HasCompactSupport θ) :
    Tendsto (fun n => ∫ x, θ x * ‖mollify (mol n) d x‖ ^ 2) atTop
      (𝓝 (∫ x, θ x * ‖d x‖ ^ 2)) := by
  have hl := locallyIntegrable_of_bdd hd hb
  have hcb : ∀ i : Fin 2, ∀ᵐ x, |d x i| ≤ B := fun i =>
    hb.mono fun x hx => (norm_apply_le (d x) i).trans hx
  have hco : ∀ (n : ℕ) (x : Plane), ‖mollify (mol n) d x‖ ^ 2
      = uconv (mol n) (fun y => d y 0) x ^ 2 + uconv (mol n) (fun y => d y 1) x ^ 2 := by
    intro n x
    have hn := isMol_mol n
    rw [norm_sq_eq, mollify_apply hn.smooth.continuous hn.compact hl,
      mollify_apply hn.smooth.continuous hn.compact hl]
  have hθi : Integrable (fun x => ‖θ x‖ * (2 * B ^ 2)) volume :=
    (hθ.integrable_of_hasCompactSupport hθc).norm.mul_const _
  refine tendsto_integral_of_dominated_convergence (fun x => ‖θ x‖ * (2 * B ^ 2))
    (fun n => ?_) hθi (fun n => ae_of_all _ fun x => ?_) ?_
  · have hn := isMol_mol n
    exact (hθ.mul ((contDiff_mollify hn.smooth hn.compact hl).continuous.norm.pow 2)
      ).aestronglyMeasurable
  · have hsq : ∀ i : Fin 2, uconv (mol n) (fun y => d y i) x ^ 2 ≤ B ^ 2 := by
      intro i
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_uconv_le (isMol_mol n) (hcb i) x) 2
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg _), hco]
    linarith [hsq 0, hsq 1]
  · filter_upwards [ae_tendsto_uconv_mol (locallyIntegrable_coord hl 0),
      ae_tendsto_uconv_mol (locallyIntegrable_coord hl 1)] with x h0 h1
    rw [norm_sq_eq]
    refine (((h0.pow 2).add (h1.pow 2)).const_mul (θ x)).congr fun n => ?_
    rw [hco]

/-- The local energy inequality for the difference of the two solutions. -/
private lemma uniqueness_local_energy
    {u v : ℝ → Plane → Plane} {p₀ : ℝ → Plane → ℝ} {T M C : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hC : 0 < C) (hs : IsSmoothEulerSolution u p₀)
    (hu : IsBoundedEulerSolution (u 0) u)
    (hv : IsBoundedEulerSolution (u 0) v)
    (huM : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M)
    (hvM : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x, ‖v t x‖ ≤ M)
    (hpressure : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), PressureControl C M (v t) (u t)) :
    ∃ L : ℝ, 0 < L ∧ ∀ F : ℝ → ℝ, Continuous F → (∀ s, 0 ≤ F s) →
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ z,
        uniqueness_energy (fun x => v t x - u t x) z (1 / 2) ≤ F t) →
      ∀ z, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        uniqueness_energy (fun x => v t x - u t x) z 1 ≤
          L * ∫ s in Ioc 0 t, F s := by
  obtain ⟨g⟩ := exists_cutoff
  obtain ⟨W, hW⟩ := hv.vorticity_bounded T
  obtain ⟨p, hp, hpc, hvp⟩ := hv.equation
  obtain ⟨q, hq, hqc, huq⟩ := hu.equation
  have h2 : TwoSolutions (u 0) u v p q := ⟨hu, hv, hp, hq, hvp, huq⟩
  obtain ⟨L, B, hL, hB, hmain⟩ := momentumPairing_localTest_le g hM hC W
  refine ⟨L, hL, fun F hF hF0 hFE z => ?_⟩
  have hθ := contDiff_localCutoff g z
  have hθc := hasCompactSupport_localCutoff g z
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ → ℝ, P = fun n s => momentumPairing (v s) (u s) (p s) (q s)
    (localTest (mol n) (localCutoff g z) fun x => v s x - u s x) := ⟨_, rfl⟩
  have hid := fun n => mollified_energy_identity h2 hT (isMol_mol n).smooth (isMol_mol n).compact
    (isMol_mol n).even hθ hθc
  have hPi : ∀ n, IntegrableOn (P n) (Ioc 0 T) volume := fun n => by
    rw [hP]
    exact (hid n).1
  have hsub : ∀ {Q : ℝ → Prop}, (∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), Q s) →
      ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), Q s := fun hQ =>
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hQ
  -- the estimate at almost every time
  have hest : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), (∀ n, |P n s| ≤ B) ∧
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, 2 * P n s ≤ L * F s + err n := by
    filter_upwards [ae_slice hv T, hvM, hsub hv.divergence_free, hW, hsub hpc, hsub hqc, hpressure,
      hFE, ae_restrict_mem measurableSet_Ioc] with s h1 h3 h4 h5 h6 h7 h8 h9 hsm
    have h10 := hmain (v s) (u s) (p s) (q s) z (F s) h1 (contDiff_slice hs.smooth_velocity s) h3
      (huM s ⟨hsm.1.le, hsm.2⟩) h4 (hs.divergence_free s) h5 h6 h7 h8 (hF0 s) h9
    rw [hP]
    exact h10
  -- the errors
  have hFi : IntegrableOn F (Ioc 0 T) volume :=
    hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ → ℝ, E = fun n s => max (2 * P n s - L * F s) 0 := ⟨_, rfl⟩
  have hE0 : ∀ n s, 0 ≤ E n s := fun n s => by
    rw [hE]
    exact le_max_right _ _
  have hEm : ∀ n, AEStronglyMeasurable (E n) (volume.restrict (Ioc 0 T)) := fun n => by
    rw [hE]
    exact (((hPi n).aestronglyMeasurable.const_mul 2).sub
      (hFi.aestronglyMeasurable.const_mul L)).sup aestronglyMeasurable_const
  have hEb : ∀ n, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ‖E n s‖ ≤ 2 * B := fun n => by
    filter_upwards [hest] with s hs1
    rw [Real.norm_of_nonneg (hE0 n s), hE]
    refine max_le ?_ (by linarith)
    have h1 := (le_abs_self _).trans (hs1.1 n)
    have h3 := mul_nonneg hL.le (hF0 s)
    linarith
  have hBi : IntegrableOn (fun _ : ℝ => 2 * B) (Ioc 0 T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hEi : ∀ n, IntegrableOn (E n) (Ioc 0 T) volume := fun n => hBi.mono' (hEm n) (hEb n)
  have hElim : Tendsto (fun n => ∫ s in Ioc 0 T, E n s) atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 T))
      (F := E) (f := fun _ => 0) (fun _ => 2 * B) hEm hBi hEb (by
        filter_upwards [hest] with s hs1
        obtain ⟨err, herr, hle⟩ := hs1.2
        have h3 : Tendsto (fun n => max (err n) 0) atTop (𝓝 0) := by
          have h4 := herr.max (tendsto_const_nhds (x := (0 : ℝ)))
          rwa [max_self] at h4
        refine squeeze_zero (fun n => hE0 n s) (fun n => ?_) h3
        rw [hE]
        exact max_le_max_right 0 (by linarith [hle n]))
    rwa [integral_zero] at h1
  -- the limit
  have hen : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ n,
      ∫ x, localCutoff g z x * ‖mollify (mol n) (fun y => v t y - u t y) x‖ ^ 2
        = 2 * ∫ s in Ioc 0 t, P n s := by
    refine ae_all_iff.2 fun n => ?_
    rw [hP]
    exact (hid n).2
  filter_upwards [hen, ae_slice hv T, ae_slice hu T, hvM, ae_restrict_mem measurableSet_Ioc]
    with t ht hvm hum hvt htm
  have hsubt : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htm.2
  have hdm : AEStronglyMeasurable (fun x => v t x - u t x) volume := hvm.sub hum
  have hdb : ∀ᵐ x, ‖v t x - u t x‖ ≤ 2 * M := by
    filter_upwards [hvt] with x hx
    linarith [norm_sub_le (v t x) (u t x), (huM t ⟨htm.1.le, htm.2⟩ x).1]
  have hle : ∀ n, ∫ x, localCutoff g z x * ‖mollify (mol n) (fun y => v t y - u t y) x‖ ^ 2
      ≤ L * (∫ s in Ioc 0 t, F s) + ∫ s in Ioc 0 T, E n s := by
    intro n
    have h1 : ∫ s in Ioc 0 t, 2 * P n s ≤ ∫ s in Ioc 0 t, (L * F s + E n s) := by
      refine integral_mono (((hPi n).mono_set hsubt).const_mul 2)
        (((hFi.mono_set hsubt).const_mul L).add ((hEi n).mono_set hsubt)) fun s => ?_
      change 2 * P n s ≤ L * F s + E n s
      have h3 : 2 * P n s - L * F s ≤ E n s := by
        rw [hE]
        exact le_max_left _ _
      linarith
    rw [integral_add ((hFi.mono_set hsubt).const_mul L) ((hEi n).mono_set hsubt),
      integral_const_mul, integral_const_mul] at h1
    have h3 : ∫ s in Ioc 0 t, E n s ≤ ∫ s in Ioc 0 T, E n s :=
      setIntegral_mono_set (hEi n) (ae_of_all _ fun s => hE0 n s) (ae_of_all _ fun _ hx => hsubt hx)
    rw [ht n]
    linarith
  have hlim := le_of_tendsto_of_tendsto'
    (uniqueness_tendsto_energy hdm hdb hθ.continuous hθc) (hElim.const_add _) hle
  rw [add_zero] at hlim
  refine le_trans ?_ hlim
  -- the cutoff is one on the disc of radius one
  unfold uniqueness_energy
  have hdi : ∀ r : ℝ, IntegrableOn (fun x => ‖v t x - u t x‖ ^ 2) (Metric.ball z r) volume :=
    fun r => uniqueness_ball_integrable hdm hdb z r
  have hl2 : LocallyIntegrable (fun x => ‖v t x - u t x‖ ^ 2) volume :=
    locallyIntegrable_of_bdd (B := (2 * M) ^ 2) (hdm.norm.pow 2) (hdb.mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_mono ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hdi 1))
    (hl2.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc) fun x => ?_
  change (Metric.ball z 1).indicator (fun x => ‖v t x - u t x‖ ^ 2) x
    ≤ localCutoff g z x * ‖v t x - u t x‖ ^ 2
  by_cases hx : x ∈ Metric.ball z 1
  · rw [Set.indicator_of_mem hx]
    have h1 : localCutoff g z x = 1 := by
      refine g.eq_one _ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [div_le_iff₀ (by norm_num)]
      linarith
    rw [h1, one_mul]
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (localCutoff_nonneg g z x) (sq_nonneg _)

private lemma uniqueness_on_interval
    {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ}
    (h : IsSmoothEulerSolution u p)
    (hu : IsBoundedEulerSolution (u 0) u)
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
      ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M)
    {v : ℝ → Plane → Plane} (hv : IsBoundedEulerSolution (u 0) v)
    (T : ℝ) (hT : 0 < T) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), v t =ᵐ[volume] u t := by
  obtain ⟨Mu, hMu⟩ := hb T
  obtain ⟨Mv, hMv⟩ := hv.velocity_bounded T
  let M := max 0 (max Mu Mv)
  have hM : 0 ≤ M := le_max_left _ _
  have huM' : Mu ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hvM' : Mv ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have huM : ∀ t ∈ Icc 0 T, ∀ x,
      ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M := by
    intro t ht x
    exact ⟨(hMu t ht x).1.trans huM', (hMu t ht x).2.trans huM'⟩
  have hvM : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x, ‖v t x‖ ≤ M := by
    filter_upwards [hMv] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans hvM'
  have huM_ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x, ‖u t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ae_of_all _ fun x => (huM t ⟨ht.1.le, ht.2⟩ x).1
  have hum := ae_slice hu T
  have hvm := ae_slice hv T
  obtain ⟨C, hC, hP⟩ := uniqueness_pressure
  have hpressure : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      PressureControl C M (v t) (u t) := by
    filter_upwards [hvm, hum, hvM, huM_ae] with t hvt hut hbvt hbut
    exact hP M hM (v t) (u t) hvt hut hbvt hbut
  obtain ⟨L, hL, hloc⟩ :=
    uniqueness_local_energy hT hM hC h hu hv huM hvM hpressure
  let d : ℝ → Plane → Plane := fun t x => v t x - u t x
  have hd : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      AEStronglyMeasurable (d t) volume ∧ ∀ᵐ x, ‖d t x‖ ≤ M + M := by
    filter_upwards [hvm, hum, hvM, huM_ae] with t hvt hut hbvt hbut
    refine ⟨hvt.sub hut, ?_⟩
    filter_upwards [hbvt, hbut] with x hvx hux
    exact (norm_sub_le (v t x) (u t x)).trans (add_le_add hvx hux)
  have hz := uniqueness_from_local_energy hL d hd hloc
  filter_upwards [hz] with t ht
  filter_upwards [ht] with x hx
  exact sub_eq_zero.mp hx

/-- **Lemma 4.1**, for a smooth solution `u` with its canonical pressure, the case that the paper
uses. If the velocity and its gradient are bounded on bounded time intervals, then `u` is the only
solution with its data in the class of Section 1.1. -/
theorem euler_unique {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ}
    (h : IsSmoothEulerSolution u p) (hp : ∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t))
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M)
    {v : ℝ → Plane → Plane} (hv : IsBoundedEulerSolution (u 0) v) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), v t =ᵐ[volume] u t := by
  have hu := isBoundedEulerSolution_of_smooth h hp hb
  have hinterval (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) → v t =ᵐ[volume] u t :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      (uniqueness_on_interval h hu hb hv ((n : ℝ) + 1) (by positivity))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr hinterval] with t ht ht0
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht n ⟨ht0, by linarith⟩

theorem isTheSolution_zero {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ}
    (h : IsSmoothEulerSolution u p) (hp : ∀ t, 0 ≤ t → IsCanonicalPressure (u t) (p t))
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M) :
    IsTheSolution 0 (u 0) u := by
  refine ⟨Or.inr ⟨rfl, isBoundedEulerSolution_of_smooth h hp hb⟩, rfl,
    h.smooth_velocity.continuous.continuousOn, fun v hv => ?_⟩
  rcases hv with ⟨h0, _⟩ | ⟨_, hv⟩
  · exact absurd h0 (lt_irrefl _)
  · exact euler_unique h hp hb hv

end NestedVortices
