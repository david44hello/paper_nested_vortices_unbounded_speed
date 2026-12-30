-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessConv
public import NestedVortices.UniquenessOneDim

/-!
# The momentum equation tested with a mollifier

For every point the mollified velocity is the primitive of the mollified momentum flux.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-- The distributional momentum equation with the pressure `p` for positive times. -/
def WeakMomentum (u : ℝ → Plane → Plane) (p : ℝ → Plane → ℝ) : Prop :=
  ∀ ψ : ℝ × Plane → Plane, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ioi (0 : ℝ) ×ˢ univ →
    ∫ z in Ioi (0 : ℝ) ×ˢ (univ : Set Plane),
      (⟪u z.1 z.2, deriv (fun s => ψ (s, z.2)) z.1⟫_ℝ
        + ⟪u z.1 z.2, fderiv ℝ (fun y => ψ (z.1, y)) z.2 (u z.1 z.2)⟫_ℝ
        + p z.1 z.2 * divergence (fun y => ψ (z.1, y)) z.2) = 0

/-- The product of the Lebesgue measure for positive times and the one of the plane. -/
abbrev timeSpace : Measure (ℝ × Plane) :=
  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure Plane)

/-- The mollified momentum flux at the point `x`. -/
def ufl (ρ : Plane → ℝ) (a : Plane → Plane) (p : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  -(∑ k, uconv (pd k ρ) (fun y => a y k * a y i) x) - uconv (pd i ρ) p x

/-! ### Local integrability in time and space -/

lemma ae_prod_of_bound {ν : Measure ℝ} [SFinite ν] {f : ℝ × Plane → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable f (ν.prod (volume : Measure Plane))) {S : Set ℝ}
    (hS : MeasurableSet S) (h : ∀ᵐ t ∂ν, t ∈ S → ∀ᵐ x : Plane, |f (t, x)| ≤ B) :
    ∀ᵐ w ∂(ν.prod (volume : Measure Plane)), w.1 ∈ S → |f w| ≤ B := by
  have h1 := hm.ae_eq_mk
  have hmk : Measurable (hm.mk f) := hm.stronglyMeasurable_mk.measurable
  have h2 : ∀ᵐ t ∂ν, ∀ᵐ x : Plane, t ∈ S → |hm.mk f (t, x)| ≤ B := by
    filter_upwards [Measure.ae_ae_of_ae_prod h1, h] with t ht1 ht2
    by_cases hts : t ∈ S
    · filter_upwards [ht1, ht2 hts] with x hx1 hx2 _
      rw [← hx1]
      exact hx2
    · exact ae_of_all _ fun x hx => absurd hx hts
  have hmeas : MeasurableSet {w : ℝ × Plane | w.1 ∈ S → |hm.mk f w| ≤ B} := by
    have e : {w : ℝ × Plane | w.1 ∈ S → |hm.mk f w| ≤ B}
        = (Prod.fst ⁻¹' S)ᶜ ∪ {w | |hm.mk f w| ≤ B} := by
      ext w
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_fst hS).compl.union (measurableSet_le hmk.abs measurable_const)
  have h3 := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := (volume : Measure Plane)) hmeas).2 h2
  filter_upwards [h1, h3] with w hw1 hw2 hw3
  rw [hw1]
  exact hw2 hw3

lemma locallyIntegrable_timeSpace {f : ℝ × Plane → ℝ} (hm : AEStronglyMeasurable f timeSpace)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x : Plane, |f (t, x)| ≤ B) :
    LocallyIntegrable f timeSpace := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨T, hT⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨B, hB⟩ := hb T
  have h1 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      t ∈ Iic T → ∀ᵐ x : Plane, |f (t, x)| ≤ B := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    rw [ae_restrict_iff' measurableSet_Ioc] at hB
    filter_upwards [hB] with t ht h0 h2
    exact ht ⟨h0, h2⟩
  have h2 := ae_prod_of_bound hm measurableSet_Iic h1
  refine Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne hm ?_
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [h2] with w hw hwK
  exact hw (hT (mem_image_of_mem _ hwK))

section
variable {u : ℝ → Plane → Plane}
  (hm : AEStronglyMeasurable (fun w : ℝ × Plane => u w.1 w.2) timeSpace)
  (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x : Plane, ‖u t x‖ ≤ M)
include hm hb

lemma locallyIntegrable_velocity (i : Fin 2) :
    LocallyIntegrable (fun w : ℝ × Plane => u w.1 w.2 i) timeSpace := by
  refine locallyIntegrable_timeSpace (aestronglyMeasurable_coord hm i) fun T => ?_
  obtain ⟨M, hM⟩ := hb T
  exact ⟨M, hM.mono fun t ht => ht.mono fun x hx => (norm_apply_le _ i).trans hx⟩

lemma locallyIntegrable_stress (k i : Fin 2) :
    LocallyIntegrable (fun w : ℝ × Plane => u w.1 w.2 k * u w.1 w.2 i) timeSpace := by
  refine locallyIntegrable_timeSpace
    ((aestronglyMeasurable_coord hm k).mul (aestronglyMeasurable_coord hm i)) fun T => ?_
  obtain ⟨M, hM⟩ := hb T
  exact ⟨M * M, hM.mono fun t ht => ht.mono fun x hx => abs_mul_coord_le hx k i⟩

end

/-! ### Products of a function of time and a kernel -/

lemma integrable_time_kernel {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace) {η : ℝ → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) {K : Plane → ℝ} (hK : Continuous K)
    (hKc : HasCompactSupport K) (x : Plane) :
    Integrable (fun w : ℝ × Plane => η w.1 * (K (x - w.2) * f w)) timeSpace := by
  have hKx : HasCompactSupport fun y => K (x - y) := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hc : HasCompactSupport fun w : ℝ × Plane => η w.1 * K (x - w.2) := by
    refine HasCompactSupport.intro (IsCompact.prod hηc hKx) fun w hw => ?_
    rw [mem_prod, not_and_or] at hw
    rcases hw with hw | hw
    · change η w.1 * K (x - w.2) = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    · have h1 : K (x - w.2) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => K (x - y)) hw
      change η w.1 * K (x - w.2) = 0
      rw [h1, mul_zero]
  refine (hf.integrable_smul_left_of_hasCompactSupport (by fun_prop) hc).congr
    (ae_of_all _ fun w => ?_)
  change η w.1 * K (x - w.2) * f w = η w.1 * (K (x - w.2) * f w)
  ring

lemma integral_time_kernel {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace) {η : ℝ → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) {K : Plane → ℝ} (hK : Continuous K)
    (hKc : HasCompactSupport K) (x : Plane) :
    Integrable (fun s => η s * uconv K (fun y => f (s, y)) x) (volume.restrict (Ioi (0 : ℝ))) ∧
      ∫ w, η w.1 * (K (x - w.2) * f w) ∂timeSpace
        = ∫ s in Ioi (0 : ℝ), η s * uconv K (fun y => f (s, y)) x := by
  have h1 := integrable_time_kernel hf hη hηc hK hKc x
  have h2 : ∀ s : ℝ, ∫ y, η s * (K (x - y) * f (s, y)) = η s * uconv K (fun y => f (s, y)) x :=
    fun s => integral_const_mul _ _
  refine ⟨h1.integral_prod_left.congr (ae_of_all _ h2), ?_⟩
  rw [integral_prod _ h1]
  exact integral_congr_ae (ae_of_all _ h2)

/-- The momentum equation tested with a function of time and the mollifier about `x`. -/
lemma tested_equation {u : ℝ → Plane → Plane} {p : ℝ → Plane → ℝ}
    (hm : AEStronglyMeasurable (fun w : ℝ × Plane => u w.1 w.2) timeSpace)
    (hb : ∀ T : ℝ, ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ x : Plane, ‖u t x‖ ≤ M)
    (hp : LocallyIntegrable (fun w : ℝ × Plane => p w.1 w.2) timeSpace) (hw : WeakMomentum u p)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : Plane) (i : Fin 2)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Ioi 0) :
    ∫ s in Ioi (0 : ℝ), (deriv η s * uconv ρ (fun y => u s y i) x + η s * ufl ρ (u s) (p s) i x)
      = 0 := by
  have hη' : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hηc' : HasCompactSupport (deriv η) := hηc.deriv
  have hρx : ContDiff ℝ ∞ fun y => ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
  have hρxc : HasCompactSupport fun y => ρ (x - y) := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hpd := fun k => (contDiff_pd hρ k).continuous
  have hpdc := fun k => hasCompactSupport_pd hρc k
  -- the test field
  have hψ : ContDiff ℝ ∞ fun w : ℝ × Plane => (η w.1 * ρ (x - w.2)) • basisVec i :=
    ((hη.comp contDiff_fst).mul (hρx.comp contDiff_snd)).smul contDiff_const
  have hzero : ∀ w : ℝ × Plane, w ∉ tsupport η ×ˢ tsupport (fun y => ρ (x - y)) →
      (η w.1 * ρ (x - w.2)) • basisVec i = 0 := by
    intro w hw
    rw [mem_prod, not_and_or] at hw
    rcases hw with hw | hw
    · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, zero_smul]
    · have h1 : ρ (x - w.2) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => ρ (x - y)) hw
      rw [h1, mul_zero, zero_smul]
  have hψc : HasCompactSupport fun w : ℝ × Plane => (η w.1 * ρ (x - w.2)) • basisVec i :=
    HasCompactSupport.intro (IsCompact.prod hηc hρxc) hzero
  have hψ0 : tsupport (fun w : ℝ × Plane => (η w.1 * ρ (x - w.2)) • basisVec i)
      ⊆ Ioi (0 : ℝ) ×ˢ univ := by
    have h1 : tsupport (fun w : ℝ × Plane => (η w.1 * ρ (x - w.2)) • basisVec i)
        ⊆ tsupport η ×ˢ tsupport (fun y => ρ (x - y)) := by
      refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
      by_contra hn
      exact hw (hzero w hn)
    exact fun w hw => ⟨hη0 (h1 hw).1, mem_univ _⟩
  have h0 := hw _ hψ hψc hψ0
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h0
  -- the integrand
  have hbas : ∀ (v : Plane) (c : ℝ), ⟪v, c • basisVec i⟫_ℝ = c * v i := by
    intro v c
    rw [real_inner_smul_right, inner_eq]
    fin_cases i <;> simp [basisVec]
  have hbas2 : ∀ j : Fin 2, basisVec i j = if j = i then 1 else 0 := by
    intro j
    fin_cases i <;> fin_cases j <;> simp [basisVec]
  have hint : ∀ w : ℝ × Plane,
      (⟪u w.1 w.2, deriv (fun s => (η s * ρ (x - w.2)) • basisVec i) w.1⟫_ℝ
        + ⟪u w.1 w.2, fderiv ℝ (fun y => (η w.1 * ρ (x - y)) • basisVec i) w.2 (u w.1 w.2)⟫_ℝ
        + p w.1 w.2 * divergence (fun y => (η w.1 * ρ (x - y)) • basisVec i) w.2)
      = deriv η w.1 * (ρ (x - w.2) * u w.1 w.2 i)
        - η w.1 * (pd 0 ρ (x - w.2) * (u w.1 w.2 0 * u w.1 w.2 i))
        - η w.1 * (pd 1 ρ (x - w.2) * (u w.1 w.2 1 * u w.1 w.2 i))
        - η w.1 * (pd i ρ (x - w.2) * p w.1 w.2) := by
    intro w
    have d1 : HasDerivAt (fun s => (η s * ρ (x - w.2)) • basisVec i)
        ((deriv η w.1 * ρ (x - w.2)) • basisVec i) w.1 :=
      (((hη.differentiable (by simp) w.1).hasDerivAt).mul_const (ρ (x - w.2))).smul_const _
    have hsm : ContDiff ℝ ∞ fun y => η w.1 * ρ (x - y) := contDiff_const.mul hρx
    have hpdc' : ∀ k : Fin 2, pd k (fun y => η w.1 * ρ (x - y)) w.2
        = -(η w.1 * pd k ρ (x - w.2)) := by
      intro k
      rw [pd_mul contDiff_const hρx, pd_comp_sub hρ]
      have h2 : pd k (fun _ : Plane => η w.1) w.2 = 0 := by
        unfold pd
        rw [fderiv_fun_const]
        rfl
      rw [h2]
      ring
    have d2 : HasFDerivAt (fun y => (η w.1 * ρ (x - y)) • basisVec i)
        ((fderiv ℝ (fun y => η w.1 * ρ (x - y)) w.2).smulRight (basisVec i)) w.2 :=
      ((hsm.differentiable (by simp) w.2).hasFDerivAt).smul_const _
    have e2 : ∀ v : Plane, fderiv ℝ (fun y => (η w.1 * ρ (x - y)) • basisVec i) w.2 v
        = (v 0 * pd 0 (fun y => η w.1 * ρ (x - y)) w.2
          + v 1 * pd 1 (fun y => η w.1 * ρ (x - y)) w.2) • basisVec i := by
      intro v
      rw [d2.fderiv, ← fderiv_eq_pd]
      rfl
    have e3 : divergence (fun y => (η w.1 * ρ (x - y)) • basisVec i) w.2
        = -(η w.1 * pd i ρ (x - w.2)) := by
      have hsv : ContDiff ℝ ∞ fun y => (η w.1 * ρ (x - y)) • basisVec i :=
        hsm.smul contDiff_const
      have hco : ∀ j : Fin 2, (fun y => ((η w.1 * ρ (x - y)) • basisVec i) j)
          = fun y => (η w.1 * ρ (x - y)) * basisVec i j := fun j => rfl
      rw [divergence_eq_pd hsv, hco, hco, pd_mul hsm contDiff_const, pd_mul hsm contDiff_const]
      have h2 : ∀ (k : Fin 2) (c : ℝ), pd k (fun _ : Plane => c) w.2 = 0 := by
        intro k c
        unfold pd
        rw [fderiv_fun_const]
        rfl
      rw [h2, h2, hpdc', hpdc', hbas2, hbas2]
      fin_cases i <;> simp
    rw [d1.deriv, e2, e3, hbas, hbas, hpdc', hpdc']
    ring
  have h0' : ∫ w, (deriv η w.1 * (ρ (x - w.2) * u w.1 w.2 i)
        - η w.1 * (pd 0 ρ (x - w.2) * (u w.1 w.2 0 * u w.1 w.2 i))
        - η w.1 * (pd 1 ρ (x - w.2) * (u w.1 w.2 1 * u w.1 w.2 i))
        - η w.1 * (pd i ρ (x - w.2) * p w.1 w.2)) ∂timeSpace = 0 := by
    rw [← h0]
    exact integral_congr_ae (ae_of_all _ fun w => (hint w).symm)
  have hu1 := locallyIntegrable_velocity hm hb i
  have hu2 := fun k => locallyIntegrable_stress hm hb k i
  have j1 := integrable_time_kernel hu1 hη' hηc' hρ.continuous hρc x
  have j2 := fun k => integrable_time_kernel (hu2 k) hη.continuous hηc (hpd k) (hpdc k) x
  have j3 := integrable_time_kernel hp hη.continuous hηc (hpd i) (hpdc i) x
  obtain ⟨k1, e1⟩ := integral_time_kernel hu1 hη' hηc' hρ.continuous hρc x
  have k2 := fun k => (integral_time_kernel (hu2 k) hη.continuous hηc (hpd k) (hpdc k) x).1
  have e2 := fun k => (integral_time_kernel (hu2 k) hη.continuous hηc (hpd k) (hpdc k) x).2
  obtain ⟨k3, e3⟩ := integral_time_kernel hp hη.continuous hηc (hpd i) (hpdc i) x
  have j12 : Integrable (fun w : ℝ × Plane => deriv η w.1 * (ρ (x - w.2) * u w.1 w.2 i)
      - η w.1 * (pd 0 ρ (x - w.2) * (u w.1 w.2 0 * u w.1 w.2 i))) timeSpace := j1.sub (j2 0)
  have j123 : Integrable (fun w : ℝ × Plane => deriv η w.1 * (ρ (x - w.2) * u w.1 w.2 i)
      - η w.1 * (pd 0 ρ (x - w.2) * (u w.1 w.2 0 * u w.1 w.2 i))
      - η w.1 * (pd 1 ρ (x - w.2) * (u w.1 w.2 1 * u w.1 w.2 i))) timeSpace := j12.sub (j2 1)
  rw [integral_sub j123 j3, integral_sub j12 (j2 1), integral_sub j1 (j2 0), e1, e2 0, e2 1, e3]
    at h0'
  have k12 : Integrable (fun s => deriv η s * uconv ρ (fun y => u s y i) x
      - η s * uconv (pd 0 ρ) (fun y => u s y 0 * u s y i) x) (volume.restrict (Ioi (0 : ℝ))) :=
    k1.sub (k2 0)
  have k123 : Integrable (fun s => deriv η s * uconv ρ (fun y => u s y i) x
      - η s * uconv (pd 0 ρ) (fun y => u s y 0 * u s y i) x
      - η s * uconv (pd 1 ρ) (fun y => u s y 1 * u s y i) x) (volume.restrict (Ioi (0 : ℝ))) :=
    k12.sub (k2 1)
  rw [← integral_sub k1 (k2 0), ← integral_sub k12 (k2 1), ← integral_sub k123 k3] at h0'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun s => ?_)) h0'
  change deriv η s * uconv ρ (fun y => u s y i) x
      + η s * (-(∑ k, uconv (pd k ρ) (fun y => u s y k * u s y i) x) - uconv (pd i ρ) (p s) x)
    = deriv η s * uconv ρ (fun y => u s y i) x
      - η s * uconv (pd 0 ρ) (fun y => u s y 0 * u s y i) x
      - η s * uconv (pd 1 ρ) (fun y => u s y 1 * u s y i) x
      - η s * uconv (pd i ρ) (fun y => p s y) x
  rw [Fin.sum_univ_two]
  ring

/-- The mollified velocity and the mollified flux are integrable on bounded time intervals. -/
lemma integrableOn_uconv {f : ℝ × Plane → ℝ} (hf : LocallyIntegrable f timeSpace) (T : ℝ)
    {K : Plane → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K) (x : Plane) :
    IntegrableOn (fun s => uconv K (fun y => f (s, y)) x) (Ioc 0 T) volume := by
  let κ : ContDiffBump (0 : ℝ) := ⟨|T| + 1, |T| + 2, by positivity, by linarith⟩
  have h1 := (integral_time_kernel hf κ.continuous κ.hasCompactSupport hK hKc x).1
  have h2 : IntegrableOn (fun s => κ s * uconv K (fun y => f (s, y)) x) (Ioc 0 T) volume :=
    IntegrableOn.mono_set h1 Ioc_subset_Ioi_self
  refine h2.congr_fun (fun s hs => ?_) measurableSet_Ioc
  change κ s * uconv K (fun y => f (s, y)) x = uconv K (fun y => f (s, y)) x
  rw [κ.one_of_mem_closedBall, one_mul]
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_pos hs.1]
  change s ≤ |T| + 1
  linarith [hs.2, le_abs_self T]

end NestedVortices
