-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessTested

/-!
# The mollified difference of two solutions is a primitive in time
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The components of the mollified difference of two velocities. -/
def mdif (ρ : Plane → ℝ) (u v : ℝ → Plane → Plane) (i : Fin 2) (s : ℝ) (x : Plane) : ℝ :=
  uconv ρ (fun y => v s y i) x - uconv ρ (fun y => u s y i) x

/-- The difference of the mollified momentum fluxes. -/
def mflux (ρ : Plane → ℝ) (u v : ℝ → Plane → Plane) (p q : ℝ → Plane → ℝ) (i : Fin 2) (s : ℝ)
    (x : Plane) : ℝ := ufl ρ (v s) (p s) i x - ufl ρ (u s) (q s) i x

/-! ### Slices -/

lemma ae_slice {u₀ : Plane → Plane} {u : ℝ → Plane → Plane} (hu : IsBoundedEulerSolution u₀ u)
    (T : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), AEStronglyMeasurable (u s) volume := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), AEStronglyMeasurable (u s) volume :=
    hu.measurable.prodMk_left
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h1

lemma ae_slice_locallyIntegrable {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (hu : IsBoundedEulerSolution u₀ u) (T : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), LocallyIntegrable (u s) volume := by
  obtain ⟨M, hM⟩ := hu.velocity_bounded T
  filter_upwards [ae_slice hu T, hM] with s h1 h2
  exact locallyIntegrable_of_bdd h1 h2

lemma timeSpace_restrict (T : ℝ) (S : Set Plane) :
    timeSpace.restrict (Icc 0 T ×ˢ S)
      = ((volume : Measure ℝ).restrict (Ioc 0 T)).prod ((volume : Measure Plane).restrict S) := by
  unfold timeSpace
  rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc]
  have h1 : Icc 0 T ∩ Ioi 0 = Ioc 0 T := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩
  rw [h1]

lemma integrable_prod_closedBall {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace)
    (T R : ℝ) : Integrable f (((volume : Measure ℝ).restrict (Ioc 0 T)).prod
      ((volume : Measure Plane).restrict (Metric.closedBall 0 R))) := by
  rw [← timeSpace_restrict]
  exact hf.integrableOn_isCompact (isCompact_Icc.prod (isCompact_closedBall 0 R))

lemma ae_slice_locallyIntegrable' {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace)
    (T : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), LocallyIntegrable (fun y => f (s, y)) volume := by
  have h1 : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      IntegrableOn (fun y => f (s, y)) (Metric.closedBall 0 (n : ℝ)) volume := fun n =>
    (integrable_prod_closedBall hf T n).prod_right_ae
  filter_upwards [ae_all_iff.2 h1] with s hs x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine ⟨Metric.closedBall 0 (n : ℝ), Metric.closedBall_mem_nhds_of_mem ?_, hs n⟩
  rwa [mem_ball_zero_iff]

/-! ### Measurability and bounds of convolutions of functions of time and space -/

lemma aestronglyMeasurable_uconv {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace)
    {K : Plane → ℝ} (hK : Continuous K) (T : ℝ) :
    AEStronglyMeasurable (fun w : ℝ × Plane => uconv K (fun y => f (w.1, y)) w.2)
      (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)) := by
  have hm : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)) := by
    have h1 := timeSpace_restrict T univ
    rw [Measure.restrict_univ] at h1
    rw [← h1]
    exact hf.aestronglyMeasurable.restrict
  have h2 : StronglyMeasurable fun w : (ℝ × Plane) × Plane =>
      K (w.1.2 - w.2) * hm.mk f (w.1.1, w.2) :=
    (hK.comp (by fun_prop)).stronglyMeasurable.mul
      (hm.stronglyMeasurable_mk.comp_measurable (by fun_prop))
  refine ⟨fun w => ∫ y, K (w.2 - y) * hm.mk f (w.1, y), h2.integral_prod_right', ?_⟩
  have h3 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 T)), ∀ x : Plane,
      uconv K (fun y => f (s, y)) x = ∫ y, K (x - y) * hm.mk f (s, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with s hs x
    exact uconv_congr_ae K hs x
  have h4 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioc 0 T))
    (ν := (volume : Measure Plane))).ae h3
  filter_upwards [h4] with w hw
  exact hw w.2

/-- A function of time and space that is measurable and bounded on a disc by an integrable function
of time. -/
structure Dominated (T r : ℝ) (w : ℝ → Plane → ℝ) : Prop where
  meas : AEStronglyMeasurable (fun z : ℝ × Plane => w z.1 z.2)
    (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane))
  bound : ∃ N : ℝ → ℝ, Integrable N (volume.restrict (Ioc 0 T)) ∧
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ∀ x : Plane, ‖x‖ ≤ r → |w s x| ≤ N s

lemma Dominated.sub {T r : ℝ} {w₁ w₂ : ℝ → Plane → ℝ} (h₁ : Dominated T r w₁)
    (h₂ : Dominated T r w₂) : Dominated T r fun s x => w₁ s x - w₂ s x := by
  obtain ⟨N₁, i₁, b₁⟩ := h₁.bound
  obtain ⟨N₂, i₂, b₂⟩ := h₂.bound
  refine ⟨h₁.meas.sub h₂.meas, fun s => N₁ s + N₂ s, i₁.add i₂, ?_⟩
  filter_upwards [b₁, b₂] with s h1 h2 x hx
  exact (abs_sub _ _).trans (add_le_add (h1 x hx) (h2 x hx))

lemma Dominated.neg {T r : ℝ} {w : ℝ → Plane → ℝ} (h : Dominated T r w) :
    Dominated T r fun s x => -w s x := by
  obtain ⟨N, i, b⟩ := h.bound
  refine ⟨h.meas.neg, N, i, ?_⟩
  filter_upwards [b] with s h1 x hx
  rw [abs_neg]
  exact h1 x hx

lemma dominated_uconv {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace)
    {K : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K) (T r : ℝ) :
    Dominated T r fun s x => uconv K (fun y => f (s, y)) x := by
  refine ⟨aestronglyMeasurable_uconv hf hK T, ?_⟩
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuous hK
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hKc).subset_closedBall 0
  have hK0 : ∀ x, R < ‖x‖ → K x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => by
      have h2 := hR h1
      rw [mem_closedBall_zero_iff] at h2
      linarith
  have hi := integrable_prod_closedBall hf T (r + R)
  refine ⟨fun s => C * ∫ y in Metric.closedBall 0 (r + R), ‖f (s, y)‖,
    hi.integral_norm_prod_left.const_mul C, ?_⟩
  filter_upwards [hi.prod_right_ae] with s hs x hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : ‖∫ y, K (x - y) * f (s, y)‖
      ≤ ∫ y, (Metric.closedBall 0 (r + R)).indicator (fun y => C * ‖f (s, y)‖) y := by
    refine norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2 (hs.norm.const_mul C))
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    by_cases hy : y ∈ Metric.closedBall (0 : Plane) (r + R)
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy, hK0, norm_zero, zero_mul]
      rw [mem_closedBall_zero_iff, not_le] at hy
      have h2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at h2
      linarith
  rw [integral_indicator measurableSet_closedBall, integral_const_mul] at h1
  exact h1

/-! ### The mollified difference is a primitive -/

lemma tendsto_uconv_initial {u₀ : Plane → Plane} {u : ℝ → Plane → Plane}
    (hu : IsBoundedEulerSolution u₀ u) {ρ : Plane → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (x : Plane) (i : Fin 2) :
    Tendsto (fun s => uconv ρ (fun y => u s y i) x - uconv ρ (fun y => u₀ y i) x)
      (𝓝[>] (0 : ℝ) ⊓ ae volume) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hρc.exists_bound_of_continuous hρ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hρx : HasCompactSupport fun y => ρ (x - y) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR⟩ := (IsCompact.isBounded hρx).subset_closedBall 0
  have h1 := (hu.initial R).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  have h2 := ae_slice_locallyIntegrable hu 1
  rw [ae_restrict_iff' measurableSet_Ioc] at h2
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ) ⊓ ae volume, s ∈ Ioc (0 : ℝ) 1 :=
    mem_inf_of_left (Ioc_mem_nhdsGT one_pos)
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ) ⊓ ae volume,
      s ∈ Ioc (0 : ℝ) 1 → LocallyIntegrable (u s) volume := mem_inf_of_right h2
  filter_upwards [h3, h4] with s hs hs'
  have hl := hs' hs
  have hl0 := hu.data_locallyIntegrable
  have hd : IntegrableOn (fun y => ‖u s y - u₀ y‖) (Metric.closedBall 0 R) volume :=
    ((hl.sub hl0).integrableOn_isCompact (isCompact_closedBall 0 R)).norm
  rw [← uconv_sub hρ hρc (locallyIntegrable_coord hl i) (locallyIntegrable_coord hl0 i)]
  have h5 : ‖∫ y, ρ (x - y) * (u s y i - u₀ y i)‖
      ≤ ∫ y, (Metric.closedBall 0 R).indicator (fun y => C * ‖u s y - u₀ y‖) y := by
    refine norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2 (hd.const_mul C))
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    by_cases hy : y ∈ Metric.closedBall (0 : Plane) R
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul (hC _) (norm_apply_le (u s y - u₀ y) i) (norm_nonneg _) hC0
    · have h6 : ρ (x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => ρ (x - y)) fun h7 => hy (hR h7)
      rw [Set.indicator_of_notMem hy, h6, norm_zero, zero_mul]
  rw [integral_indicator measurableSet_closedBall, integral_const_mul] at h5
  exact h5

/-- The hypotheses on the two solutions. -/
structure TwoSolutions (u₀ : Plane → Plane) (u v : ℝ → Plane → Plane) (p q : ℝ → Plane → ℝ) :
    Prop where
  hu : IsBoundedEulerSolution u₀ u
  hv : IsBoundedEulerSolution u₀ v
  hp : LocallyIntegrable (fun w : ℝ × Plane => p w.1 w.2) timeSpace
  hq : LocallyIntegrable (fun w : ℝ × Plane => q w.1 w.2) timeSpace
  hvp : WeakMomentum v p
  huq : WeakMomentum u q

section
variable {u₀ : Plane → Plane} {u v : ℝ → Plane → Plane} {p q : ℝ → Plane → ℝ}
  (h : TwoSolutions u₀ u v p q) {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
include h hρ hρc

lemma TwoSolutions.dominated_mdif (i : Fin 2) (T r : ℝ) :
    Dominated T r fun s x => mdif ρ u v i s x :=
  (dominated_uconv (locallyIntegrable_velocity h.hv.measurable h.hv.velocity_bounded i)
    hρ.continuous hρc T r).sub
    (dominated_uconv (locallyIntegrable_velocity h.hu.measurable h.hu.velocity_bounded i)
      hρ.continuous hρc T r)

omit h in
lemma dominated_ufl {w : ℝ → Plane → Plane} {r : ℝ → Plane → ℝ}
    (hw : IsBoundedEulerSolution u₀ w)
    (hr : LocallyIntegrable (fun z : ℝ × Plane => r z.1 z.2) timeSpace) (i : Fin 2) (T R : ℝ) :
    Dominated T R fun s x => ufl ρ (w s) (r s) i x := by
  have h1 := fun k => dominated_uconv
    (locallyIntegrable_stress hw.measurable hw.velocity_bounded k i)
    (contDiff_pd hρ k).continuous (hasCompactSupport_pd hρc k) T R
  have h2 := dominated_uconv hr (contDiff_pd hρ i).continuous (hasCompactSupport_pd hρc i) T R
  have h3 := ((h1 0).neg.sub (h1 1)).sub h2
  have e : (fun (s : ℝ) (x : Plane) => ufl ρ (w s) (r s) i x)
      = fun s x => -uconv (pd 0 ρ) (fun y => w s y 0 * w s y i) x
        - uconv (pd 1 ρ) (fun y => w s y 1 * w s y i) x - uconv (pd i ρ) (fun y => r s y) x := by
    funext s x
    unfold ufl
    rw [Fin.sum_univ_two]
    ring
  rw [e]
  exact h3

lemma TwoSolutions.dominated_mflux (i : Fin 2) (T r : ℝ) :
    Dominated T r fun s x => mflux ρ u v p q i s x :=
  (dominated_ufl hρ hρc h.hv h.hp i T r).sub (dominated_ufl hρ hρc h.hu h.hq i T r)

omit h in
lemma integrableOn_ufl {w : ℝ → Plane → Plane} {r : ℝ → Plane → ℝ}
    (hw : IsBoundedEulerSolution u₀ w)
    (hr : LocallyIntegrable (fun z : ℝ × Plane => r z.1 z.2) timeSpace) (i : Fin 2) (T : ℝ)
    (x : Plane) : IntegrableOn (fun s => ufl ρ (w s) (r s) i x) (Ioc 0 T) volume := by
  have h1 := fun k => integrableOn_uconv
    (locallyIntegrable_stress hw.measurable hw.velocity_bounded k i) T
    (contDiff_pd hρ k).continuous (hasCompactSupport_pd hρc k) x
  have h2 := integrableOn_uconv hr T (contDiff_pd hρ i).continuous (hasCompactSupport_pd hρc i) x
  have h3 := ((h1 0).add (h1 1)).neg.sub h2
  refine h3.congr (ae_of_all _ fun s => ?_)
  change -(uconv (pd 0 ρ) (fun y => w s y 0 * w s y i) x
    + uconv (pd 1 ρ) (fun y => w s y 1 * w s y i) x) - uconv (pd i ρ) (fun y => r s y) x
    = -(∑ k, uconv (pd k ρ) (fun y => w s y k * w s y i) x) - uconv (pd i ρ) (r s) x
  rw [Fin.sum_univ_two]

lemma TwoSolutions.integrableOn_mflux (i : Fin 2) (T : ℝ) (x : Plane) :
    IntegrableOn (fun s => mflux ρ u v p q i s x) (Ioc 0 T) volume :=
  (integrableOn_ufl hρ hρc h.hv h.hp i T x).sub (integrableOn_ufl hρ hρc h.hu h.hq i T x)

lemma TwoSolutions.integrableOn_mdif (i : Fin 2) (T : ℝ) (x : Plane) :
    IntegrableOn (fun s => mdif ρ u v i s x) (Ioc 0 T) volume :=
  (integrableOn_uconv (locallyIntegrable_velocity h.hv.measurable h.hv.velocity_bounded i) T
    hρ.continuous hρc x).sub
    (integrableOn_uconv (locallyIntegrable_velocity h.hu.measurable h.hu.velocity_bounded i) T
      hρ.continuous hρc x)

omit h in
lemma tested_on_interval {w : ℝ → Plane → Plane} {r : ℝ → Plane → ℝ}
    (hw : IsBoundedEulerSolution u₀ w)
    (hr : LocallyIntegrable (fun z : ℝ × Plane => r z.1 z.2) timeSpace) (hwr : WeakMomentum w r)
    (i : Fin 2) {T : ℝ} (x : Plane) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηT : tsupport η ⊆ Ioo 0 T) :
    (∫ s in Ioc 0 T, deriv η s * uconv ρ (fun y => w s y i) x)
      + ∫ s in Ioc 0 T, η s * ufl ρ (w s) (r s) i x = 0 := by
  have h1 := tested_equation hw.measurable hw.velocity_bounded hr hwr hρ hρc x i hη hηc
    (fun s hs => (hηT hs).1)
  have hη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨C', hC'⟩ := hηc.deriv.exists_bound_of_continuous hη'
  have i1 : IntegrableOn (fun s => deriv η s * uconv ρ (fun y => w s y i) x) (Ioc 0 T) volume :=
    (integrableOn_uconv (locallyIntegrable_velocity hw.measurable hw.velocity_bounded i) T
      hρ.continuous hρc x).bdd_mul (c := C') hη'.aestronglyMeasurable (ae_of_all _ hC')
  have i2 : IntegrableOn (fun s => η s * ufl ρ (w s) (r s) i x) (Ioc 0 T) volume :=
    (integrableOn_ufl hρ hρc hw hr i T x).bdd_mul (c := C) hη.continuous.aestronglyMeasurable
      (ae_of_all _ hC)
  rw [← integral_add i1 i2]
  refine Eq.trans ?_ h1
  symm
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Ioc 0 T) (t := Ioi (0 : ℝ))
    measurableSet_Ioi Ioc_subset_Ioi_self fun s hs => ?_
  have h2 : s ∉ tsupport η := fun h3 => hs.2 (Ioo_subset_Ioc_self (hηT h3))
  have h3 : deriv η s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h4 => h2 (tsupport_deriv_subset (f := η) h4)
  rw [image_eq_zero_of_notMem_tsupport h2, h3, zero_mul, zero_mul, add_zero]

/-- For every point the mollified difference is the primitive of the mollified flux. -/
lemma TwoSolutions.mdif_eq {T : ℝ} (hT : 0 < T) (i : Fin 2) (x : Plane) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      mdif ρ u v i t x = ∫ s in Ioc 0 t, mflux ρ u v p q i s x := by
  have hA := h.integrableOn_mdif hρ hρc i T x
  have hB := h.integrableOn_mflux hρ hρc i T x
  have hBc : IntegrableOn (fun s => mflux ρ u v p q i s x) (Icc 0 T) volume := by
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have hcont : ContinuousOn (fun t => ∫ s in Ioc 0 t, mflux ρ u v p q i s x) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive hBc
  have hH : IntegrableOn (fun t => ∫ s in Ioc 0 t, mflux ρ u v p q i s x) (Ioc 0 T) volume :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 := ae_zero_of_weak_deriv
    (h := fun t => mdif ρ u v i t x - ∫ s in Ioc 0 t, mflux ρ u v p q i s x) hT (hA.sub hH)
    (fun η hη hηc hηT => by
      have hη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
      obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hη.continuous
      obtain ⟨C', hC'⟩ := hηc.deriv.exists_bound_of_continuous hη'
      have ev := tested_on_interval hρ hρc h.hv h.hp h.hvp i x hη hηc hηT
      have eu := tested_on_interval hρ hρc h.hu h.hq h.huq i x hη hηc hηT
      have jv := (integrableOn_uconv (locallyIntegrable_velocity h.hv.measurable
        h.hv.velocity_bounded i) T hρ.continuous hρc x).bdd_mul (c := C')
        hη'.aestronglyMeasurable (ae_of_all _ hC')
      have ju := (integrableOn_uconv (locallyIntegrable_velocity h.hu.measurable
        h.hu.velocity_bounded i) T hρ.continuous hρc x).bdd_mul (c := C')
        hη'.aestronglyMeasurable (ae_of_all _ hC')
      have kv := (integrableOn_ufl hρ hρc h.hv h.hp i T x).bdd_mul (c := C)
        hη.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have ku := (integrableOn_ufl hρ hρc h.hu h.hq i T x).bdd_mul (c := C)
        hη.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have e1 : ∫ s in Ioc 0 T, deriv η s * mdif ρ u v i s x
          = (∫ s in Ioc 0 T, deriv η s * uconv ρ (fun y => v s y i) x)
            - ∫ s in Ioc 0 T, deriv η s * uconv ρ (fun y => u s y i) x := by
        rw [← integral_sub jv ju]
        exact integral_congr_ae (ae_of_all _ fun s => mul_sub _ _ _)
      have e2 : ∫ s in Ioc 0 T, η s * mflux ρ u v p q i s x
          = (∫ s in Ioc 0 T, η s * ufl ρ (v s) (p s) i x)
            - ∫ s in Ioc 0 T, η s * ufl ρ (u s) (q s) i x := by
        rw [← integral_sub kv ku]
        exact integral_congr_ae (ae_of_all _ fun s => mul_sub _ _ _)
      have hη0 : ∀ s, s ∉ Ioo 0 T → η s = 0 := fun s hs =>
        image_eq_zero_of_notMem_tsupport fun h2 => hs (hηT h2)
      have hprim : ∀ s, 0 ≤ s → ∫ r in Ioc 0 s, deriv η r = η s := by
        intro s hs
        rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_deriv_eq_sub
          (fun r _ => hη.differentiable (by simp) r) (hη'.intervalIntegrable _ _),
          hη0 0 fun h2 => lt_irrefl _ h2.1, sub_zero]
      have hpm := primitive_mul hT.le (F := deriv η) (G := fun s => mflux ρ u v p q i s x)
        (hη'.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hB
      rw [hprim T hT.le, hη0 T fun h2 => lt_irrefl _ h2.2, zero_mul] at hpm
      have e3 : ∫ s in Ioc 0 T, (∫ r in Ioc 0 s, deriv η r) * mflux ρ u v p q i s x
          = ∫ s in Ioc 0 T, η s * mflux ρ u v p q i s x := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        change (∫ r in Ioc 0 s, deriv η r) * mflux ρ u v p q i s x = η s * mflux ρ u v p q i s x
        rw [hprim s hs.1.le]
      have jA : IntegrableOn (fun s => deriv η s * mdif ρ u v i s x) (Ioc 0 T) volume :=
        hA.bdd_mul (c := C') hη'.aestronglyMeasurable (ae_of_all _ hC')
      have jH : IntegrableOn (fun s => deriv η s * ∫ r in Ioc 0 s, mflux ρ u v p q i r x)
          (Ioc 0 T) volume := hH.bdd_mul (c := C') hη'.aestronglyMeasurable (ae_of_all _ hC')
      have e4 : ∫ s in Ioc 0 T, deriv η s
            * (mdif ρ u v i s x - ∫ r in Ioc 0 s, mflux ρ u v p q i r x)
          = (∫ s in Ioc 0 T, deriv η s * mdif ρ u v i s x)
            - ∫ s in Ioc 0 T, deriv η s * ∫ r in Ioc 0 s, mflux ρ u v p q i r x := by
        rw [← integral_sub jA jH]
        exact integral_congr_ae (ae_of_all _ fun s => mul_sub _ _ _)
      rw [e4]
      linarith)
    (by
      have t1 := (tendsto_uconv_initial h.hv hρ.continuous hρc x i).sub
        (tendsto_uconv_initial h.hu hρ.continuous hρc x i)
      have t2 : Tendsto (fun t => ∫ s in Ioc 0 t, mflux ρ u v p q i s x)
          (𝓝[>] (0 : ℝ) ⊓ ae volume) (𝓝 0) := by
        have h2 := hcont 0 ⟨le_rfl, hT.le⟩
        change Tendsto (fun t => ∫ s in Ioc 0 t, mflux ρ u v p q i s x) (𝓝[Icc 0 T] 0)
          (𝓝 (∫ s in Ioc (0 : ℝ) 0, mflux ρ u v p q i s x)) at h2
        rw [Ioc_self, Measure.restrict_empty, integral_zero_measure] at h2
        exact (h2.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT))).mono_left inf_le_left
      have t3 := t1.sub t2
      rw [sub_zero, sub_zero] at t3
      refine t3.congr fun s => ?_
      unfold mdif
      ring)
  filter_upwards [h1] with t ht
  exact sub_eq_zero.1 ht

lemma TwoSolutions.mdif_sq {T : ℝ} (hT : 0 < T) (i : Fin 2) (x : Plane) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), mdif ρ u v i t x ^ 2
      = 2 * ∫ s in Ioc 0 t, mdif ρ u v i s x * mflux ρ u v p q i s x := by
  have h1 := h.mdif_eq hρ hρc hT i x
  have hB := h.integrableOn_mflux hρ hρc i T x
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht htm
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htm.2
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
  have h3 : ∫ s in Ioc 0 t, mdif ρ u v i s x * mflux ρ u v p q i s x
      = ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, mflux ρ u v p q i r x) * mflux ρ u v p q i s x := by
    refine integral_congr_ae (h2.mono fun s hs => ?_)
    change mdif ρ u v i s x * mflux ρ u v p q i s x = _
    rw [hs]
  have h4 := primitive_mul htm.1.le (hB.mono_set hsub) (hB.mono_set hsub)
  have h5 : ∫ s in Ioc 0 t, mflux ρ u v p q i s x * ∫ r in Ioc 0 s, mflux ρ u v p q i r x
      = ∫ s in Ioc 0 t, (∫ r in Ioc 0 s, mflux ρ u v p q i r x) * mflux ρ u v p q i s x :=
    integral_congr_ae (ae_of_all _ fun s => mul_comm _ _)
  rw [h5] at h4
  rw [h3, ht]
  linarith

end

end NestedVortices
