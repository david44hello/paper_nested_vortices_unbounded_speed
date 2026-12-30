-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.UniquenessPrimitive

/-!
# The energy identity for the mollified difference of two solutions
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian

noncomputable section

namespace NestedVortices

/-! ### Exchange of the order of almost every time and almost every point -/

lemma ae_ae_swap {ν : Measure ℝ} [SFinite ν] {f k : ℝ × Plane → ℝ}
    (hf : AEStronglyMeasurable f (ν.prod (volume : Measure Plane)))
    (hk : AEStronglyMeasurable k (ν.prod (volume : Measure Plane)))
    (h : ∀ᵐ x : Plane, ∀ᵐ t ∂ν, f (t, x) = k (t, x)) :
    ∀ᵐ t ∂ν, ∀ᵐ x : Plane, f (t, x) = k (t, x) := by
  have hfk : AEStronglyMeasurable (fun w => f w - k w) (ν.prod (volume : Measure Plane)) :=
    hf.sub hk
  have hz : ∫⁻ w, ‖f w - k w‖ₑ ∂(ν.prod (volume : Measure Plane)) = 0 := by
    rw [lintegral_prod_symm _ hfk.enorm]
    refine (lintegral_congr_ae (h.mono fun x hx => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae (hx.mono fun t ht => ?_)).trans lintegral_zero
    change ‖f (t, x) - k (t, x)‖ₑ = 0
    rw [ht, sub_self, enorm_zero]
  rw [lintegral_eq_zero_iff' hfk.enorm] at hz
  filter_upwards [Measure.ae_ae_of_ae_prod hz] with t ht
  filter_upwards [ht] with x hx
  have h1 : ‖f (t, x) - k (t, x)‖ₑ = 0 := hx
  exact sub_eq_zero.1 (enorm_eq_zero.1 h1)

lemma restrict_Ioc_prod {T t : ℝ} (ht : t ≤ T) :
    ((volume : Measure ℝ).restrict (Ioc 0 t)).prod (volume : Measure Plane)
      = (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)).restrict
          (Iic t ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic]
  have h1 : Iic t ∩ Ioc 0 T = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht⟩⟩
  rw [h1]

/-- If for every point a function of time is the primitive of `w`, then so is its integral over the
plane. -/
lemma integral_primitive {T : ℝ} {f w : ℝ × Plane → ℝ}
    (hf : AEStronglyMeasurable f
      (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)))
    (hw : Integrable w (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)))
    (h : ∀ x : Plane, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      f (t, x) = 2 * ∫ s in Ioc 0 t, w (s, x)) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ∫ x, f (t, x) = 2 * ∫ s in Ioc 0 t, ∫ x, w (s, x) := by
  obtain ⟨w', hw', hww⟩ := hw.aestronglyMeasurable
  -- the primitive of the representative is measurable
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Plane → ℝ, G = fun z =>
      2 * ∫ s in Ioc 0 T, (Iic z.1).indicator (fun s => w' (s, z.2)) s := ⟨_, rfl⟩
  have hGm : StronglyMeasurable G := by
    have h1 : StronglyMeasurable fun r : (ℝ × Plane) × ℝ =>
        ({r : (ℝ × Plane) × ℝ | r.2 ≤ r.1.1}).indicator (fun r => w' (r.2, r.1.2)) r :=
      (hw'.comp_measurable (by fun_prop)).indicator
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    have h2 := (h1.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc 0 T))).const_mul 2
    rw [hG]
    exact h2
  have hGe : ∀ t ∈ Ioc 0 T, ∀ x, G (t, x) = 2 * ∫ s in Ioc 0 t, w' (s, x) := by
    intro t ht x
    rw [hG]
    change 2 * ∫ s in Ioc 0 T, (Iic t).indicator (fun s => w' (s, x)) s = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have h1 : Iic t ∩ Ioc 0 T = Ioc 0 t := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    rw [h1]
  have hx : ∀ᵐ x : Plane, ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 T)),
      w (s, x) = w' (s, x) := by
    have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure ℝ).restrict (Ioc 0 T))).quasiMeasurePreserving.ae hww
    exact Measure.ae_ae_of_ae_prod h1
  have hxG : ∀ᵐ x : Plane, ∀ t ∈ Ioc 0 T, ∫ s in Ioc 0 t, w (s, x) = ∫ s in Ioc 0 t, w' (s, x) := by
    filter_upwards [hx] with x hx1 t ht
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hx1)
  have h1 : ∀ᵐ x : Plane, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 T)),
      f (t, x) = G (t, x) := by
    filter_upwards [hxG] with x hx1
    filter_upwards [h x, ae_restrict_mem measurableSet_Ioc] with t ht htm
    rw [ht, hGe t htm x, hx1 t htm]
  filter_upwards [ae_ae_swap hf hGm.aestronglyMeasurable h1, ae_restrict_mem measurableSet_Ioc]
    with t ht htm
  have h2 : ∫ x, f (t, x) = ∫ x, 2 * ∫ s in Ioc 0 t, w (s, x) := by
    refine integral_congr_ae ?_
    filter_upwards [ht, hxG] with x hx1 hx2
    rw [hx1, hGe t htm x, hx2 t htm]
  have h3 : Integrable w (((volume : Measure ℝ).restrict (Ioc 0 t)).prod
      (volume : Measure Plane)) := by
    rw [restrict_Ioc_prod htm.2]
    exact hw.restrict
  rw [h2, integral_const_mul]
  congr 1
  exact integral_integral_swap (f := fun (x : Plane) (s : ℝ) => w (s, x)) h3.swap

/-! ### The integral over the plane of the mollified flux -/

lemma integral_ufl_mul {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρe : ∀ x, ρ (-x) = ρ x) {a : Plane → Plane} {p : Plane → ℝ}
    (ha : ∀ k i : Fin 2, LocallyIntegrable (fun x => a x k * a x i) volume)
    (hp : LocallyIntegrable p volume) {φ : Plane → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (i : Fin 2) :
    Integrable (fun x => ufl ρ a p i x * φ x) volume ∧
      ∫ x, ufl ρ a p i x * φ x = flux a p (uconv ρ φ) i := by
  have hi : ∀ (k : Fin 2) {f : Plane → ℝ}, LocallyIntegrable f volume →
      Integrable (fun x => uconv (pd k ρ) f x * φ x) volume := fun k {f} hf =>
    ((contDiff_uconv (contDiff_pd hρ k) (hasCompactSupport_pd hρc k) hf).continuous.mul hφ
      ).integrable_of_hasCompactSupport hφc.mul_left
  have e : (fun x => ufl ρ a p i x * φ x) = fun x =>
      -(uconv (pd 0 ρ) (fun y => a y 0 * a y i) x * φ x)
        - uconv (pd 1 ρ) (fun y => a y 1 * a y i) x * φ x - uconv (pd i ρ) p x * φ x := by
    funext x
    unfold ufl
    rw [Fin.sum_univ_two]
    ring
  have j0 : Integrable (fun x => -(uconv (pd 0 ρ) (fun y => a y 0 * a y i) x * φ x)) volume :=
    (hi 0 (ha 0 i)).neg
  have j1 := hi 1 (ha 1 i)
  have j2 := hi i hp
  have j01 : Integrable (fun x => -(uconv (pd 0 ρ) (fun y => a y 0 * a y i) x * φ x)
        - uconv (pd 1 ρ) (fun y => a y 1 * a y i) x * φ x) volume := j0.sub j1
  rw [e]
  refine ⟨j01.sub j2, ?_⟩
  rw [integral_sub j01 j2, integral_sub j0 j1, integral_neg,
    uconv_pd_symm hρ hρc hρe (ha 0 i) hφ hφc, uconv_pd_symm hρ hρc hρe (ha 1 i) hφ hφc,
    uconv_pd_symm hρ hρc hρe hp hφ hφc]
  unfold flux
  rw [Fin.sum_univ_two]
  ring

section
variable {u₀ : Plane → Plane} {u v : ℝ → Plane → Plane} {p q : ℝ → Plane → ℝ}
  (h : TwoSolutions u₀ u v p q) {ρ θ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
  (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
include h hρ hρc

/-- The mollified difference is bounded. -/
lemma TwoSolutions.exists_mdif_le (i : Fin 2) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ∀ x, |mdif ρ u v i s x| ≤ B := by
  have key : ∀ {w : ℝ → Plane → Plane}, IsBoundedEulerSolution u₀ w → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), ∀ x, |uconv ρ (fun y => w s y i) x| ≤ B := by
    intro w hw
    obtain ⟨M, hM⟩ := hw.velocity_bounded T
    have hρi : Integrable (fun y => |ρ y|) volume :=
      (hρ.continuous.integrable_of_hasCompactSupport hρc).norm
    refine ⟨(∫ y, |ρ y|) * |M|, mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _),
      ?_⟩
    filter_upwards [hM] with s hs x
    have h1 : ‖∫ y, ρ (x - y) * w s y i‖ ≤ ∫ y, |ρ (x - y)| * |M| := by
      refine norm_integral_le_of_norm_le ((hρi.comp_sub_left x).mul_const _) ?_
      filter_upwards [hs] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_apply_le _ i).trans (hy.trans (le_abs_self M)))
        (norm_nonneg _)
    rw [integral_mul_const, integral_sub_left_eq_self (fun y => |ρ y|) volume x] at h1
    exact h1
  obtain ⟨B₁, h₁, b₁⟩ := key h.hv
  obtain ⟨B₂, h₂, b₂⟩ := key h.hu
  refine ⟨B₁ + B₂, add_nonneg h₁ h₂, ?_⟩
  filter_upwards [b₁, b₂] with s h1 h2 x
  exact (abs_sub _ _).trans (add_le_add (h1 x) (h2 x))

include hθ hθc

lemma TwoSolutions.integrable_density (i : Fin 2) (T : ℝ) :
    Integrable (fun z : ℝ × Plane => θ z.2 * (mdif ρ u v i z.1 z.2 * mflux ρ u v p q i z.1 z.2))
      (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)) := by
  obtain ⟨r, hr⟩ := (IsCompact.isBounded hθc).subset_closedBall 0
  have hθ0 : ∀ x, r < ‖x‖ → θ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => by
      have h2 := hr h1
      rw [mem_closedBall_zero_iff] at h2
      linarith
  obtain ⟨B, hB0, hB⟩ := h.exists_mdif_le hρ hρc i T
  have hA := h.dominated_mdif hρ hρc i T r
  have hF := h.dominated_mflux hρ hρc i T r
  obtain ⟨N, hN, hNb⟩ := hF.bound
  have hθi : Integrable θ (volume : Measure Plane) :=
    hθ.continuous.integrable_of_hasCompactSupport hθc
  have h1 : Integrable (fun z : ℝ × Plane => (B * N z.1) * ‖θ z.2‖)
      (((volume : Measure ℝ).restrict (Ioc 0 T)).prod (volume : Measure Plane)) :=
    (hN.const_mul B).mul_prod hθi.norm
  refine h1.mono' ((hθ.continuous.comp continuous_snd).aestronglyMeasurable.mul
    (hA.meas.mul hF.meas)) ?_
  have h2 : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 T)), ∀ x : Plane,
      ‖θ x * (mdif ρ u v i s x * mflux ρ u v p q i s x)‖ ≤ (B * N s) * ‖θ x‖ := by
    filter_upwards [hB, hNb] with s hs1 hs2 x
    by_cases hx : r < ‖x‖
    · rw [hθ0 x hx, zero_mul, norm_zero, mul_zero]
    · rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hs1 x) (hs2 x (not_lt.1 hx)) (abs_nonneg _) hB0
  have h3 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioc 0 T))
    (ν := (volume : Measure Plane))).ae h2
  filter_upwards [h3] with z hz
  exact hz z.2

lemma TwoSolutions.energy_component {T : ℝ} (hT : 0 < T) (i : Fin 2) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∫ x, θ x * mdif ρ u v i t x ^ 2
      = 2 * ∫ s in Ioc 0 t, ∫ x, θ x * (mdif ρ u v i s x * mflux ρ u v p q i s x) := by
  refine integral_primitive (T := T) (f := fun z => θ z.2 * mdif ρ u v i z.1 z.2 ^ 2)
    (w := fun z => θ z.2 * (mdif ρ u v i z.1 z.2 * mflux ρ u v p q i z.1 z.2))
    ((hθ.continuous.comp continuous_snd).aestronglyMeasurable.mul
      ((h.dominated_mdif hρ hρc i T 0).meas.pow 2))
    (h.integrable_density hρ hρc hθ hθc i T) fun x => ?_
  filter_upwards [h.mdif_sq hρ hρc hT i x] with t ht
  change θ x * mdif ρ u v i t x ^ 2
    = 2 * ∫ s in Ioc 0 t, θ x * (mdif ρ u v i s x * mflux ρ u v p q i s x)
  rw [ht, integral_const_mul]
  ring

/-- The integrated flux is the momentum pairing with the localized mollified difference. -/
lemma TwoSolutions.pairing_eq_integral (hρe : ∀ x, ρ (-x) = ρ x) (T : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      ∑ i, ∫ x, θ x * (mdif ρ u v i s x * mflux ρ u v p q i s x)
        = momentumPairing (v s) (u s) (p s) (q s) (localTest ρ θ fun x => v s x - u s x) := by
  obtain ⟨M₁, hM₁⟩ := h.hv.velocity_bounded T
  obtain ⟨M₂, hM₂⟩ := h.hu.velocity_bounded T
  filter_upwards [ae_slice h.hv T, ae_slice h.hu T, hM₁, hM₂, ae_slice_locallyIntegrable' h.hp T,
    ae_slice_locallyIntegrable' h.hq T] with s hvm hum hvM huM hps hqs
  have hvl := locallyIntegrable_of_bdd hvm hvM
  have hul := locallyIntegrable_of_bdd hum huM
  have hdl : LocallyIntegrable (fun x => v s x - u s x) volume := hvl.sub hul
  have hvM' : ∀ᵐ x, ‖v s x‖ ≤ max M₁ M₂ := hvM.mono fun x hx => hx.trans (le_max_left _ _)
  have huM' : ∀ᵐ x, ‖u s x‖ ≤ max M₁ M₂ := huM.mono fun x hx => hx.trans (le_max_right _ _)
  rw [momentumPairing_eq hvm hum hvM' huM' hps hqs (contDiff_localTest hρ hρc hθ hdl)
    (hasCompactSupport_localTest hρ hρc hθ hθc hdl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmd : (fun y => θ y * uconv ρ (fun w => (v s w - u s w) i) y)
      = fun y => θ y * mdif ρ u v i s y := by
    funext y
    unfold mdif
    rw [← uconv_sub hρ.continuous hρc (locallyIntegrable_coord hvl i)
      (locallyIntegrable_coord hul i)]
    rfl
  have hco : (fun y => localTest ρ θ (fun x => v s x - u s x) y i)
      = uconv ρ fun y => θ y * mdif ρ u v i s y := by
    rw [← hmd]
    exact funext fun x => localTest_apply hρ hρc hθ hdl x i
  rw [hco]
  have hφ : Continuous fun y => θ y * mdif ρ u v i s y :=
    hθ.continuous.mul ((contDiff_uconv hρ hρc (locallyIntegrable_coord hvl i)).continuous.sub
      (contDiff_uconv hρ hρc (locallyIntegrable_coord hul i)).continuous)
  have hφc : HasCompactSupport fun y => θ y * mdif ρ u v i s y := hθc.mul_right
  obtain ⟨iv, ev⟩ := integral_ufl_mul hρ hρc hρe (fun k i => locallyIntegrable_quad hvm hvM k i)
    hps hφ hφc i
  obtain ⟨iu, eu⟩ := integral_ufl_mul hρ hρc hρe (fun k i => locallyIntegrable_quad hum huM k i)
    hqs hφ hφc i
  have ev' : ∫ x, ufl ρ (v s) (p s) i x * (θ x * mdif ρ u v i s x)
      = flux (v s) (p s) (uconv ρ fun y => θ y * mdif ρ u v i s y) i := ev
  have eu' : ∫ x, ufl ρ (u s) (q s) i x * (θ x * mdif ρ u v i s x)
      = flux (u s) (q s) (uconv ρ fun y => θ y * mdif ρ u v i s y) i := eu
  rw [← ev', ← eu', ← integral_sub iv iu]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change θ x * (mdif ρ u v i s x * (ufl ρ (v s) (p s) i x - ufl ρ (u s) (q s) i x))
    = ufl ρ (v s) (p s) i x * (θ x * mdif ρ u v i s x)
      - ufl ρ (u s) (q s) i x * (θ x * mdif ρ u v i s x)
  ring

end

/-- The energy identity for the mollified difference `ρ * (v - u)` of two solutions with the same
data, localized with `θ`. -/
theorem mollified_energy_identity {u₀ : Plane → Plane} {u v : ℝ → Plane → Plane}
    {p q : ℝ → Plane → ℝ} (h : TwoSolutions u₀ u v p q) {T : ℝ} (hT : 0 < T) {ρ θ : Plane → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (hρe : ∀ x, ρ (-x) = ρ x)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    IntegrableOn (fun s => momentumPairing (v s) (u s) (p s) (q s)
        (localTest ρ θ fun x => v s x - u s x)) (Ioc 0 T) volume ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        ∫ x, θ x * ‖mollify ρ (fun y => v t y - u t y) x‖ ^ 2
          = 2 * ∫ s in Ioc 0 t, momentumPairing (v s) (u s) (p s) (q s)
              (localTest ρ θ fun x => v s x - u s x) := by
  have hpair := h.pairing_eq_integral hρ hρc hθ hθc hρe T
  have hi : ∀ i : Fin 2, IntegrableOn
      (fun s => ∫ x, θ x * (mdif ρ u v i s x * mflux ρ u v p q i s x)) (Ioc 0 T) volume := fun i =>
    (h.integrable_density hρ hρc hθ hθc i T).integral_prod_left
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).congr hpair, ?_⟩
  filter_upwards [h.energy_component hρ hρc hθ hθc hT 0, h.energy_component hρ hρc hθ hθc hT 1,
    ae_slice_locallyIntegrable h.hv T, ae_slice_locallyIntegrable h.hu T,
    ae_restrict_mem measurableSet_Ioc] with t h0 h1 hvl hul htm
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htm.2
  have hdl : LocallyIntegrable (fun x => v t x - u t x) volume := hvl.sub hul
  have hco : ∀ (i : Fin 2) (x : Plane),
      mollify ρ (fun y => v t y - u t y) x i = mdif ρ u v i t x := by
    intro i x
    rw [mollify_apply hρ.continuous hρc hdl]
    exact uconv_sub hρ.continuous hρc (locallyIntegrable_coord hvl i)
      (locallyIntegrable_coord hul i) x
  have hc : ∀ i : Fin 2, Integrable (fun x => θ x * mdif ρ u v i t x ^ 2) volume := fun i =>
    (hθ.continuous.mul (((contDiff_uconv hρ hρc (locallyIntegrable_coord hvl i)).continuous.sub
      (contDiff_uconv hρ hρc (locallyIntegrable_coord hul i)).continuous).pow 2)
      ).integrable_of_hasCompactSupport hθc.mul_right
  have h2 : ∫ x, θ x * ‖mollify ρ (fun y => v t y - u t y) x‖ ^ 2
      = (∫ x, θ x * mdif ρ u v 0 t x ^ 2) + ∫ x, θ x * mdif ρ u v 1 t x ^ 2 := by
    rw [← integral_add (hc 0) (hc 1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change θ x * ‖mollify ρ (fun y => v t y - u t y) x‖ ^ 2
      = θ x * mdif ρ u v 0 t x ^ 2 + θ x * mdif ρ u v 1 t x ^ 2
    rw [norm_sq_eq, hco, hco]
    ring
  have h3 : ∫ s in Ioc 0 t, momentumPairing (v s) (u s) (p s) (q s)
        (localTest ρ θ fun x => v s x - u s x)
      = (∫ s in Ioc 0 t, ∫ x, θ x * (mdif ρ u v 0 s x * mflux ρ u v p q 0 s x))
        + ∫ s in Ioc 0 t, ∫ x, θ x * (mdif ρ u v 1 s x * mflux ρ u v p q 1 s x) := by
    rw [← integral_add ((hi 0).mono_set hsub) ((hi 1).mono_set hsub)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpair] with s hs
    rw [← hs, Fin.sum_univ_two]
  rw [h2, h0, h1, h3]
  ring

end NestedVortices
