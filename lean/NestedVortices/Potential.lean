-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NestedVortices.Calculus

/-!
# The potential of a test function with mean zero
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian Convolution

noncomputable section

namespace NestedVortices

private def potential_D (i : Fin 2) (u : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ u x (basisVec i)

private def potential_kernel (x : Plane) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.log ‖x‖

private def potential_N (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, potential_kernel (x - y) * f y

private def potential_avg (a : ℝ) (K f : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, K (a • (x - y)) * f y

private lemma potential_smooth_D {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (i : Fin 2) : ContDiff ℝ ∞ (potential_D i u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  exact L.contDiff.comp hd

private lemma potential_swap {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 2) :
    potential_D i (potential_D j u) = potential_D j (potential_D i u) := by
  funext x
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have he (k l : Fin 2) :
      potential_D k (potential_D l u) x =
        fderiv ℝ (fderiv ℝ u) x (basisVec k) (basisVec l) := by
    let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (basisVec l)
    have h := L.hasFDerivAt.comp x
      ((hd.differentiable (by simp)) x).hasFDerivAt
    change fderiv ℝ (L ∘ fderiv ℝ u) x (basisVec k) = _
    rw [h.fderiv]
    rfl
  rw [he, he]
  have hs : IsSymmSndFDerivAt ℝ u x :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

private lemma potential_support {z : Plane} {f : Plane → ℝ}
    (hs : ∀ x, 2 < ‖x - z‖ → f x = 0) :
    HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  apply (isCompact_closedBall z 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact le_of_not_gt fun h => hx (hs x h)

private lemma potential_support_D {z : Plane} {f : Plane → ℝ}
    (hs : ∀ x, 2 < ‖x - z‖ → f x = 0) (i : Fin 2) :
    ∀ x, 2 < ‖x - z‖ → potential_D i f x = 0 := by
  intro x hx
  have hc : Continuous (fun y : Plane => ‖y - z‖) :=
    (continuous_id.sub continuous_const).norm
  have he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hs y hy
  rw [potential_D, he.fderiv_eq]
  simp

private lemma potential_integrable {z : Plane} {f : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ x, 2 < ‖x - z‖ → f x = 0) :
    Integrable f volume :=
  hf.integrable_of_hasCompactSupport (potential_support hs)

private lemma potential_integrable_mul {z : Plane} {f g : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ x, 2 < ‖x - z‖ → f x = 0)
    (hg : Continuous g) :
    Integrable (fun y => g y * f y) volume := by
  apply potential_integrable (z := z) (hg.mul hf)
  intro y hy
  simp [hs y hy]

private lemma potential_center {z : Plane} {f g : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ x, 2 < ‖x - z‖ → f x = 0)
    (hzero : ∫ y, f y = 0) (hg : Continuous g) (c : ℝ) :
    (∫ y, (g y - c) * f y) = ∫ y, g y * f y := by
  have hi := potential_integrable hf hs
  have hj := potential_integrable_mul hf hs hg
  simp_rw [sub_mul]
  rw [integral_sub hj (hi.const_mul c), integral_const_mul, hzero]
  ring

private lemma potential_estimate {z : Plane} {f g : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ x, 2 < ‖x - z‖ → f x = 0)
    (hg : Continuous g) {M : ℝ}
    (hb : ∀ y, ‖y - z‖ ≤ 2 → |g y| ≤ M) :
    |∫ y, g y * f y| ≤ M * ∫ y, |f y| := by
  have hi := potential_integrable hf hs
  have hj := potential_integrable_mul hf hs hg
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono hj.norm (hi.abs.const_mul M)
  intro y
  change ‖g y * f y‖ ≤ M * |f y|
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy : ‖y - z‖ ≤ 2
  · exact mul_le_mul_of_nonneg_right (hb y hy) (abs_nonneg _)
  · simp [hs y (lt_of_not_ge hy)]

private lemma potential_uniform {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    (G : ι → Plane → E) (hG : ∀ i, Continuous (G i)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, ∀ x ∈ Metric.closedBall (0 : Plane) 2, ‖G i x‖ ≤ M := by
  classical
  have aux (i : ι) :
      ∃ c : ℝ, ∀ x ∈ Metric.closedBall (0 : Plane) 2, ‖G i x‖ ≤ c :=
    (isCompact_closedBall (0 : Plane) 2).exists_bound_of_continuousOn
      (hG i).continuousOn
  choose c hc using aux
  refine ⟨∑ i, |c i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  intro i x hx
  exact (hc i x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |c j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

private lemma potential_extension :
    ∃ K : Plane → ℝ, ContDiff ℝ ∞ K ∧
      ∀ x, 1 / 4 ≤ ‖x‖ → K x = potential_kernel x := by
  let b : ContDiffBump (0 : Plane) :=
    ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hsq : ContDiff ℝ ∞ (fun x : Plane => ‖x‖ ^ 2) := by
    simp only [norm_sq_eq]
    have hp (i : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x i) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
    exact ((hp 0).pow 2).add ((hp 1).pow 2)
  have hb : ContDiff ℝ ∞ (fun x : Plane => ‖x‖ ^ 2 + b x) :=
    hsq.add b.contDiff
  have hpos (x : Plane) : 0 < ‖x‖ ^ 2 + b x := by
    by_cases hx : x = 0
    · subst x
      have h0 : b 0 = 1 := by
        apply b.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_self]
        exact b.rIn_pos.le
      simp [h0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hn' : 0 ≤ b x := by apply b.nonneg
      exact add_pos_of_pos_of_nonneg (pow_pos hn 2) hn'
  refine ⟨fun x => (2 * Real.pi)⁻¹ * (Real.log (‖x‖ ^ 2 + b x) / 2),
    contDiff_const.mul ((hb.log (fun x => (hpos x).ne')).div_const 2), ?_⟩
  intro x hx
  have hbx : b x = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    exact hx
  change (2 * Real.pi)⁻¹ * (Real.log (‖x‖ ^ 2 + b x) / 2) = _
  rw [hbx, add_zero, Real.log_pow, potential_kernel]
  push_cast
  ring

private lemma potential_local_eq {z x : Plane} {f K : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ y, 2 < ‖y - z‖ → f y = 0)
    (hzero : ∫ y, f y = 0) (hK : Continuous K)
    (he : ∀ w, 1 / 4 ≤ ‖w‖ → K w = potential_kernel w)
    (hx : 4 ≤ ‖x - z‖) :
    potential_N f =ᶠ[𝓝 x] potential_avg ‖x - z‖⁻¹ K f := by
  let a := ‖x - z‖⁻¹
  have hr : 0 < ‖x - z‖ := by linarith
  have ha : 0 < a := inv_pos.mpr hr
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)] with u hu
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hu
  let g : Plane → ℝ := fun y => K (a • (u - y))
  have hg : Continuous g := by
    unfold g
    have hl : Continuous fun y : Plane => a • (u - y) := by fun_prop
    exact hK.comp hl
  change (∫ y, potential_kernel (u - y) * f y) = ∫ y, g y * f y
  rw [← potential_center hf hs hzero hg ((2 * Real.pi)⁻¹ * Real.log a)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : ‖y - z‖ ≤ 2
  · have h₁ := dist_triangle x u z
    have h₂ := dist_triangle u y z
    simp only [dist_eq_norm] at h₁ h₂
    have huy : 0 < ‖u - y‖ := by linarith
    have hlarge : 1 / 4 ≤ ‖a • (u - y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      change 1 / 4 ≤ ‖x - z‖⁻¹ * ‖u - y‖
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hr).mpr
      linarith
    change potential_kernel (u - y) * f y =
      (K (a • (u - y)) - (2 * Real.pi)⁻¹ * Real.log a) * f y
    rw [he _ hlarge, potential_kernel, potential_kernel, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha, Real.log_mul ha.ne' huy.ne']
    ring
  · simp [hs y (lt_of_not_ge hy)]

private lemma potential_differentiate_avg {z : Plane} {f K : Plane → ℝ}
    (hf : Continuous f) (hs : ∀ y, 2 < ‖y - z‖ → f y = 0)
    (hK : ContDiff ℝ ∞ K) (a c : ℝ) (i : Fin 2) (x : Plane) :
    potential_D i (fun u => c * potential_avg a K f u) x =
      (c * a) * potential_avg a (potential_D i K) f x := by
  have hD : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  let F' : Plane → Plane → Plane →L[ℝ] ℝ := fun u y => f y • (a • fderiv ℝ K (a • (u - y)))
  have hl : Continuous fun p : Plane × Plane => a • (p.1 - p.2) := by fun_prop
  have hcont : Continuous fun p : Plane × Plane => a • fderiv ℝ K (a • (p.1 - p.2)) :=
    (hD.comp hl).const_smul a
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_closedBall z 2)).exists_bound_of_continuousOn hcont.continuousOn
  have hslice : ∀ u, Continuous fun y : Plane => a • (u - y) := fun u => by fun_prop
  have hF'c : ∀ u, Continuous (F' u) := fun u =>
    hf.smul ((hD.comp (hslice u)).const_smul a)
  have key : HasFDerivAt (fun u => ∫ y, K (a • (u - y)) * f y) (∫ y, F' x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure Plane))
      (F := fun u y => K (a • (u - y)) * f y) (F' := F') (bound := fun y => |f y| * M)
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun u =>
        ((hK.continuous.comp (hslice u)).mul hf).aestronglyMeasurable)
      (potential_integrable_mul hf hs (hK.continuous.comp (hslice x)))
      (hF'c x).aestronglyMeasurable (ae_of_all _ fun y u hu => ?_)
      ((potential_integrable hf hs).abs.mul_const M) (ae_of_all _ fun y u hu => ?_)
    · change ‖f y • (a • fderiv ℝ K (a • (u - y)))‖ ≤ |f y| * M
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hy : ‖y - z‖ ≤ 2
      · refine mul_le_mul_of_nonneg_left (hM (u, y) ⟨Metric.ball_subset_closedBall hu, ?_⟩)
          (abs_nonneg _)
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hy
      · rw [hs y (lt_of_not_ge hy), abs_zero, zero_mul, zero_mul]
    · have h1 : HasFDerivAt (fun w : Plane => a • (w - y)) (a • ContinuousLinearMap.id ℝ Plane) u :=
        ((hasFDerivAt_id u).sub_const y).const_smul a
      have h2 : HasFDerivAt (fun w : Plane => K (a • (w - y)))
          ((fderiv ℝ K (a • (u - y))).comp (a • ContinuousLinearMap.id ℝ Plane)) u :=
        (hK.differentiable (by simp) _).hasFDerivAt.comp u h1
      have h3 : (fderiv ℝ K (a • (u - y))).comp (a • ContinuousLinearMap.id ℝ Plane)
          = a • fderiv ℝ K (a • (u - y)) := by
        ext v
        change fderiv ℝ K (a • (u - y)) (a • v) = a • fderiv ℝ K (a • (u - y)) v
        rw [map_smul]
      rw [h3] at h2
      exact h2.mul_const (f y)
  have hint : Integrable (F' x) volume :=
    (hF'c x).integrable_of_hasCompactSupport (potential_support hs).smul_right
  have hc : HasFDerivAt (fun u => c * potential_avg a K f u) (c • ∫ y, F' x y) x :=
    key.const_mul c
  rw [potential_D, hc.fderiv]
  change c * (∫ y, F' x y) (basisVec i) = (c * a) * ∫ y, potential_D i K (a • (x - y)) * f y
  rw [ContinuousLinearMap.integral_apply hint, mul_assoc, ← integral_const_mul a]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change f y * (a * fderiv ℝ K (a • (x - y)) (basisVec i))
    = a * (fderiv ℝ K (a • (x - y)) (basisVec i) * f y)
  ring

private lemma potential_step {z x : Plane} {f K u : Plane → ℝ}
    {a c : ℝ} (hf : Continuous f)
    (hs : ∀ y, 2 < ‖y - z‖ → f y = 0)
    (hK : ContDiff ℝ ∞ K)
    (he : u =ᶠ[𝓝 x] fun v => c * potential_avg a K f v)
    (i : Fin 2) :
    potential_D i u =ᶠ[𝓝 x]
      fun v => (c * a) * potential_avg a (potential_D i K) f v := by
  have hne : ∀ᶠ v in 𝓝 x, u =ᶠ[𝓝 v] fun w => c * potential_avg a K f w :=
    eventually_eventually_nhds.mpr he
  filter_upwards [hne] with v hv
  change fderiv ℝ u v (basisVec i) = _
  rw [hv.fderiv_eq]
  exact potential_differentiate_avg hf hs hK a c i v

private lemma potential_geometry {z x : Plane} (hx : 4 ≤ ‖x - z‖) :
    let a := ‖x - z‖⁻¹
    let P := fun y : Plane => a • (x - y)
    0 < a ∧ a ≤ 1 ∧
    P z ∈ Metric.closedBall (0 : Plane) 2 ∧
    ∀ y, ‖y - z‖ ≤ 2 →
      P y ∈ Metric.closedBall (0 : Plane) 2 ∧ ‖P y - P z‖ ≤ a * 2 := by
  dsimp only
  have hr : 0 < ‖x - z‖ := by linarith
  have ha : 0 < ‖x - z‖⁻¹ := inv_pos.mpr hr
  have ha' : ‖x - z‖⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have hz : ‖‖x - z‖⁻¹ • (x - z)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ hr.ne']
  refine ⟨ha, by linarith, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hz]
    norm_num
  · intro y hy
    have hd :
        ‖‖x - z‖⁻¹ • (x - y) - ‖x - z‖⁻¹ • (x - z)‖ ≤ ‖x - z‖⁻¹ * 2 := by
      rw [← smul_sub, show x - y - (x - z) = z - y by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_sub_rev z y]
      exact mul_le_mul_of_nonneg_left hy ha.le
    refine ⟨?_, hd⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := norm_sub_le (‖x - z‖⁻¹ • (x - y) - ‖x - z‖⁻¹ • (x - z))
      (-(‖x - z‖⁻¹ • (x - z)))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hz] at ht
    linarith

private lemma potential_lipschitz {G : Plane → ℝ} (hG : ContDiff ℝ ∞ G)
    {M : ℝ}
    (hb : ∀ v ∈ Metric.closedBall (0 : Plane) 2, ‖fderiv ℝ G v‖ ≤ M)
    {p q : Plane} (hp : p ∈ Metric.closedBall (0 : Plane) 2)
    (hq : q ∈ Metric.closedBall (0 : Plane) 2) :
    |G p - G q| ≤ M * ‖p - q‖ := by
  have h := (convex_closedBall (0 : Plane) 2).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hG.differentiable (by simp) v) hb hq hp
  rw [← Real.norm_eq_abs]
  simpa only [norm_sub_rev] using h

private lemma potential_far :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (f : Plane → ℝ), Continuous f →
      (∀ y, 2 < ‖y - z‖ → f y = 0) → ∫ y, f y = 0 →
      ∀ x, 4 ≤ ‖x - z‖ →
        (∀ i, |potential_D i (potential_N f) x| ≤ C * ∫ y, |f y|) ∧
        (∀ i j, |potential_D i (potential_D j (potential_N f)) x| ≤
          C * ‖x - z‖⁻¹ ^ 3 * ∫ y, |f y|) ∧
        (∀ i j k, |potential_D i (potential_D j (potential_D k (potential_N f))) x| ≤
          C * ‖x - z‖⁻¹ ^ 3 * ∫ y, |f y|) := by
  obtain ⟨K, hK, he⟩ := potential_extension
  have h₁ (i : Fin 2) := potential_smooth_D hK i
  have h₂ (i j : Fin 2) := potential_smooth_D (h₁ j) i
  have h₃ (i j k : Fin 2) := potential_smooth_D (h₂ j k) i
  obtain ⟨M₁, hM₁, b₁⟩ := potential_uniform
    (fun i : Fin 2 => potential_D i K) (fun i => (h₁ i).continuous)
  obtain ⟨M₂, hM₂, b₂⟩ := potential_uniform
    (fun ij : Fin 2 × Fin 2 =>
      fderiv ℝ (potential_D ij.1 (potential_D ij.2 K)))
    (fun ij => (show ContDiff ℝ ∞
      (fderiv ℝ (potential_D ij.1 (potential_D ij.2 K))) from
        (h₂ ij.1 ij.2).fderiv_right (by simp)).continuous)
  obtain ⟨M₃, hM₃, b₃⟩ := potential_uniform
    (fun ijk : Fin 2 × Fin 2 × Fin 2 =>
      potential_D ijk.1 (potential_D ijk.2.1 (potential_D ijk.2.2 K)))
    (fun ijk => (h₃ ijk.1 ijk.2.1 ijk.2.2).continuous)
  let C := 1 + M₁ + 2 * M₂ + M₃
  have hC₁ : M₁ ≤ C := by unfold C; linarith
  have hC₂ : 2 * M₂ ≤ C := by unfold C; linarith
  have hC₃ : M₃ ≤ C := by unfold C; linarith
  refine ⟨C, by unfold C; linarith, ?_⟩
  intro z f hf hs hzero x hx
  let a := ‖x - z‖⁻¹
  let P : Plane → Plane := fun y => a • (x - y)
  let I := ∫ y, |f y|
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg _)
  have hP : Continuous P := by
    unfold P
    fun_prop
  obtain ⟨ha, ha', hpz, hpy⟩ := potential_geometry hx
  change 0 < a at ha
  change a ≤ 1 at ha'
  change P z ∈ Metric.closedBall (0 : Plane) 2 at hpz
  change ∀ y, ‖y - z‖ ≤ 2 →
    P y ∈ Metric.closedBall (0 : Plane) 2 ∧ ‖P y - P z‖ ≤ a * 2 at hpy
  have hlocal : potential_N f =ᶠ[𝓝 x] potential_avg a K f :=
    potential_local_eq hf hs hzero hK.continuous he hx
  have d₁ (i : Fin 2) : potential_D i (potential_N f) =ᶠ[𝓝 x]
      fun v => a * potential_avg a (potential_D i K) f v := by
    have hlocal' : potential_N f =ᶠ[𝓝 x] fun v => (1 : ℝ) * potential_avg a K f v := by
      simpa only [one_mul] using hlocal
    simpa only [one_mul] using potential_step hf hs hK hlocal' i
  have d₂ (i j : Fin 2) :
      potential_D i (potential_D j (potential_N f)) =ᶠ[𝓝 x]
        fun v => a ^ 2 * potential_avg a (potential_D i (potential_D j K)) f v := by
    simpa only [pow_two] using potential_step hf hs (h₁ j) (d₁ j) i
  have d₃ (i j k : Fin 2) :
      potential_D i (potential_D j (potential_D k (potential_N f))) =ᶠ[𝓝 x]
        fun v => a ^ 3 *
          potential_avg a (potential_D i (potential_D j (potential_D k K))) f v := by
    simpa only [show a ^ 3 = a ^ 2 * a by ring] using
      potential_step hf hs (h₂ j k) (d₂ j k) i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hb : |potential_avg a (potential_D i K) f x| ≤ M₁ * I := by
      apply potential_estimate (g := fun y => potential_D i K (P y))
        hf hs ((h₁ i).continuous.comp hP)
      intro y hy
      rw [← Real.norm_eq_abs]
      exact b₁ i (P y) (hpy y hy).1
    rw [(d₁ i).self_of_nhds, abs_mul, abs_of_pos ha]
    change a * |potential_avg a (potential_D i K) f x| ≤ C * I
    calc
      _ ≤ a * (M₁ * I) := mul_le_mul_of_nonneg_left hb ha.le
      _ ≤ 1 * (M₁ * I) := mul_le_mul_of_nonneg_right ha' (mul_nonneg hM₁ hI)
      _ ≤ C * I := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hC₁ hI
  · intro i j
    let G := potential_D i (potential_D j K)
    have hG : ContDiff ℝ ∞ G := h₂ i j
    have hg : Continuous (fun y => G (P y)) := hG.continuous.comp hP
    have hb : |potential_avg a G f x| ≤ (M₂ * (a * 2)) * I := by
      change |∫ y, G (P y) * f y| ≤ _
      rw [← potential_center hf hs hzero hg (G (P z))]
      apply potential_estimate hf hs (hg.sub continuous_const)
      intro y hy
      have h := potential_lipschitz hG (b₂ (i, j)) (hpy y hy).1 hpz
      exact h.trans (mul_le_mul_of_nonneg_left (hpy y hy).2 hM₂)
    rw [(d₂ i j).self_of_nhds, abs_mul, abs_of_nonneg (sq_nonneg a)]
    change a ^ 2 * |potential_avg a G f x| ≤ C * a ^ 3 * I
    calc
      _ ≤ a ^ 2 * ((M₂ * (a * 2)) * I) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg a)
      _ = 2 * M₂ * a ^ 3 * I := by ring
      _ ≤ C * a ^ 3 * I :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₂ (pow_nonneg ha.le 3)) hI
  · intro i j k
    let G := potential_D i (potential_D j (potential_D k K))
    have hG : ContDiff ℝ ∞ G := h₃ i j k
    have hb : |potential_avg a G f x| ≤ M₃ * I := by
      apply potential_estimate (g := fun y => G (P y)) hf hs (hG.continuous.comp hP)
      intro y hy
      rw [← Real.norm_eq_abs]
      exact b₃ (i, j, k) (P y) (hpy y hy).1
    rw [(d₃ i j k).self_of_nhds, abs_mul, abs_of_pos (pow_pos ha 3)]
    change a ^ 3 * |potential_avg a G f x| ≤ C * a ^ 3 * I
    calc
      _ ≤ a ^ 3 * (M₃ * I) := mul_le_mul_of_nonneg_left hb (pow_nonneg ha.le 3)
      _ = M₃ * a ^ 3 * I := by ring
      _ ≤ C * a ^ 3 * I :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₃ (pow_nonneg ha.le 3)) hI

private lemma potential_tail_weight (z : Plane) :
    IntegrableOn (fun x : Plane => ‖x - z‖⁻¹ ^ 3)
      (Metric.closedBall z 4)ᶜ volume := by
  have h0 : Integrable (fun x : Plane => (1 + ‖x‖) ^ (-3 : ℝ)) volume := by
    refine integrable_one_add_norm ?_
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
    norm_num
  have h1 : Integrable (fun x : Plane => 2 * (1 + ‖x - z‖) ^ (-3 : ℝ)) volume :=
    (h0.comp_sub_right z).const_mul 2
  have hm : Measurable fun x : Plane => ‖x - z‖⁻¹ ^ 3 := by fun_prop
  refine h1.integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.compl)] with x hx
  have hx' : 4 < ‖x - z‖ := by
    change x ∉ Metric.closedBall z 4 at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact lt_of_not_ge hx
  have hr : 0 < ‖x - z‖ := by linarith only [hx']
  have h2 : (1 + ‖x - z‖) ^ (-3 : ℝ) = ((1 + ‖x - z‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (1 + ‖x - z‖) ^ 3 ≤ 2 * ‖x - z‖ ^ 3 := by
    calc (1 + ‖x - z‖) ^ 3 ≤ (5 / 4 * ‖x - z‖) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hx']) 3
      _ = 125 / 64 * ‖x - z‖ ^ 3 := by ring
      _ ≤ 2 * ‖x - z‖ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [Real.norm_of_nonneg (by positivity), h2, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h3

private lemma potential_integrable_tail {z : Plane} {g : Plane → ℝ}
    (hg : Continuous g) {M : ℝ}
    (ht : ∀ x, 4 ≤ ‖x - z‖ → |g x| ≤ M * ‖x - z‖⁻¹ ^ 3) :
    Integrable g volume := by
  have hw : Integrable (fun x : Plane => ‖x - z‖⁻¹ ^ 3)
      (volume.restrict (Metric.closedBall z 4)ᶜ) :=
    potential_tail_weight z
  have he : IntegrableOn g (Metric.closedBall z 4)ᶜ volume := by
    apply (hw.const_mul M).mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.compl)]
      with x hx
    have hx' : 4 ≤ ‖x - z‖ := by
      change x ∉ Metric.closedBall z 4 at hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      exact (lt_of_not_ge hx).le
    rw [Real.norm_eq_abs]
    exact ht x hx'
  have hi : IntegrableOn g (Metric.closedBall z 4) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall z 4)
  have hu := hi.union he
  rw [union_compl_self, integrableOn_univ] at hu
  exact hu

private lemma potential_bounded {z : Plane} {g : Plane → ℝ}
    (hg : Continuous g) {M : ℝ}
    (ht : ∀ x, 4 ≤ ‖x - z‖ → |g x| ≤ M) :
    ∃ A : ℝ, ∀ x, ‖g x‖ ≤ A := by
  obtain ⟨B, hb⟩ := (isCompact_closedBall z 4).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B M, ?_⟩
  intro x
  by_cases hx : ‖x - z‖ ≤ 4
  · apply (hb x ?_).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx
  · rw [Real.norm_eq_abs]
    exact (ht x (lt_of_not_ge hx).le).trans (le_max_right _ _)

private lemma potential_bounded_tail {z : Plane} {g : Plane → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ x, 4 ≤ ‖x - z‖ → |g x| ≤ M * ‖x - z‖⁻¹ ^ 3) :
    ∃ A : ℝ, ∀ x, ‖g x‖ ≤ A := by
  apply potential_bounded (z := z) (M := M) hg
  intro x hx
  have hp : 0 < ‖x - z‖ := by linarith
  have ha : ‖x - z‖⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hb : ‖x - z‖⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hp.le) ha
  exact (ht x hx).trans (mul_le_of_le_one_right hM hb)

private lemma potential_product {u v : Plane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hb : ∃ A : ℝ, ∀ x, ‖u x‖ ≤ A) (hi : Integrable v volume) :
    Integrable (fun x => u x * v x) volume := by
  obtain ⟨A, hA⟩ := hb
  apply (hi.norm.const_mul A).mono' (hu.mul hv).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖u x * v x‖ ≤ A * ‖v x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)

private lemma potential_ibp {u v : Plane → ℝ} (i : Fin 2)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h₀ : Integrable (fun x => u x * v x) volume)
    (h₁ : Integrable (fun x => potential_D i u x * v x) volume)
    (h₂ : Integrable (fun x => u x * potential_D i v x) volume) :
    (∫ x, u x * potential_D i v x) =
      -∫ x, potential_D i u x * v x := by
  have hdu := hu.differentiable (by simp)
  have hdv := hv.differentiable (by simp)
  unfold potential_D at *
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;>
    first | exact h₀ | exact h₁ | exact h₂ | exact fun x _ => hdu x | exact fun x _ => hdv x

private lemma potential_energy {N f : Plane → ℝ} (hN : ContDiff ℝ ∞ N)
    (ht : ∀ x, potential_D 0 (potential_D 0 N) x +
      potential_D 1 (potential_D 1 N) x = f x)
    (hb₁ : ∀ i, ∃ A : ℝ, ∀ x, ‖potential_D i N x‖ ≤ A)
    (hb₂ : ∀ i j, ∃ A : ℝ, ∀ x, ‖potential_D i (potential_D j N) x‖ ≤ A)
    (hi₂ : ∀ i j, Integrable (potential_D i (potential_D j N)) volume)
    (hi₃ : ∀ i j k, Integrable
      (potential_D i (potential_D j (potential_D k N))) volume) :
    ∀ i j, (∫ x, secondPartial i j N x ^ 2) ≤ ∫ x, f x ^ 2 := by
  let A := potential_D 0 (potential_D 0 N)
  let B := potential_D 1 (potential_D 1 N)
  let H := potential_D 0 (potential_D 1 N)
  let v := potential_D 1 N
  have hs₁ (i : Fin 2) := potential_smooth_D hN i
  have hs₂ (i j : Fin 2) := potential_smooth_D (hs₁ j) i
  have hA : ContDiff ℝ ∞ A := hs₂ 0 0
  have hB : ContDiff ℝ ∞ B := hs₂ 1 1
  have hH : ContDiff ℝ ∞ H := hs₂ 0 1
  have hv : ContDiff ℝ ∞ v := hs₁ 1
  have hAA : Integrable (fun x => A x * A x) volume :=
    potential_product hA.continuous hA.continuous (hb₂ 0 0) (hi₂ 0 0)
  have hBB : Integrable (fun x => B x * B x) volume :=
    potential_product hB.continuous hB.continuous (hb₂ 1 1) (hi₂ 1 1)
  have hHH : Integrable (fun x => H x * H x) volume :=
    potential_product hH.continuous hH.continuous (hb₂ 0 1) (hi₂ 0 1)
  have hBA : Integrable (fun x => B x * A x) volume :=
    potential_product hB.continuous hA.continuous (hb₂ 1 1) (hi₂ 0 0)
  have hvH : Integrable (fun x => v x * H x) volume :=
    potential_product hv.continuous hH.continuous (hb₁ 1) (hi₂ 0 1)
  have hvA : Integrable (fun x => v x * A x) volume :=
    potential_product hv.continuous hA.continuous (hb₁ 1) (hi₂ 0 0)
  have hvDH : Integrable (fun x => v x * potential_D 0 H x) volume :=
    potential_product hv.continuous (potential_smooth_D hH 0).continuous
      (hb₁ 1) (hi₃ 0 0 1)
  have hvDA : Integrable (fun x => v x * potential_D 1 A x) volume :=
    potential_product hv.continuous (potential_smooth_D hA 1).continuous
      (hb₁ 1) (hi₃ 1 0 0)
  have hcomm : potential_D 1 A = potential_D 0 H := by
    change potential_D 1 (potential_D 0 (potential_D 0 N)) =
      potential_D 0 (potential_D 0 (potential_D 1 N))
    rw [potential_swap (hs₁ 0) 1 0, potential_swap hN 1 0]
  have hp : (∫ x, v x * potential_D 0 H x) = -∫ x, H x * H x :=
    potential_ibp 0 hv hH hvH hHH hvDH
  have hq : (∫ x, v x * potential_D 1 A x) = -∫ x, B x * A x :=
    potential_ibp 1 hv hA hvA hBA hvDA
  rw [hcomm] at hq
  have hcross : (∫ x, B x * A x) = ∫ x, H x * H x :=
    neg_injective (hq.symm.trans hp)
  have hsum : (∫ x, f x ^ 2) =
      (∫ x, A x * A x) + (∫ x, B x * B x) + 2 * ∫ x, H x * H x := by
    calc
      _ = ∫ x, (A x * A x + B x * B x) + 2 * (B x * A x) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        have htx : A x + B x = f x := ht x
        change f x ^ 2 = A x * A x + B x * B x + 2 * (B x * A x)
        rw [← htx]
        ring
      _ = _ := by
        have hAB : Integrable (fun x => A x * A x + B x * B x) volume := hAA.add hBB
        rw [integral_add hAB (hBA.const_mul 2), integral_add hAA hBB,
          integral_const_mul, hcross]
  have hnA : 0 ≤ ∫ x, A x * A x :=
    integral_nonneg (fun x => mul_self_nonneg _)
  have hnB : 0 ≤ ∫ x, B x * B x :=
    integral_nonneg (fun x => mul_self_nonneg _)
  have hnH : 0 ≤ ∫ x, H x * H x :=
    integral_nonneg (fun x => mul_self_nonneg _)
  intro i j
  rw [hsum]
  simp only [pow_two]
  fin_cases i <;> fin_cases j
  · change (∫ x, A x * A x) ≤ _
    linarith only [hnA, hnB, hnH]
  · change (∫ x, H x * H x) ≤ _
    linarith only [hnA, hnB, hnH]
  · change (∫ x, potential_D 1 (potential_D 0 N) x *
      potential_D 1 (potential_D 0 N) x) ≤ _
    rw [potential_swap hN 1 0]
    change (∫ x, H x * H x) ≤ _
    linarith only [hnA, hnB, hnH]
  · change (∫ x, B x * B x) ≤ _
    linarith only [hnA, hnB, hnH]

private lemma potential_trace {N : Plane → ℝ} (hN : ContDiff ℝ ∞ N)
    (x : Plane) :
    Δ N x = potential_D 0 (potential_D 0 N) x +
      potential_D 1 (potential_D 1 N) x := by
  rw [laplacian_eq_sum (hN.of_le two_le_infty), Fin.sum_univ_two]
  rfl

/-! ### The logarithmic convolution -/

private lemma potential_conv_eq (k f : Plane → ℝ) :
    (fun x => ∫ y, k (x - y) * f y) = k ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_def, ← integral_sub_left_eq_self
    (fun t => ContinuousLinearMap.mul ℝ ℝ (k t) (f (x - t))) volume x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change k (x - y) * f y = k (x - y) * f (x - (x - y))
  rw [sub_sub_cancel]

private lemma potential_conv_regular {k f : Plane → ℝ} (hk : LocallyIntegrable k volume)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x => ∫ y, k (x - y) * f y) ∧
      ∀ i, potential_D i (fun x => ∫ y, k (x - y) * f y)
        = fun x => ∫ y, k (x - y) * potential_D i f y := by
  constructor
  · rw [potential_conv_eq]
    exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk hf
  · intro i
    rw [potential_conv_eq, potential_conv_eq]
    funext x
    have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hk
      (hf.of_le (by simp)) x
    rw [potential_D, h1.fderiv]
    exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hk (hc.fderiv ℝ)
      (hf.continuous_fderiv (by simp)) x (basisVec i)

private lemma potential_log_locallyIntegrable :
    LocallyIntegrable (fun x : Plane => Real.log ‖x‖) volume := by
  have h1 : LocallyIntegrable (fun x : Plane => Real.log (max ‖x‖ 1)) volume := by
    refine Continuous.locallyIntegrable ?_
    exact (continuous_norm.max continuous_const).log
      fun x => (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have h2 : LocallyIntegrable (fun x : Plane => min (Real.log ‖x‖) 0) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ (ae_of_all _ fun x => ?_) ?_
    · rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
      norm_num
    · rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
      norm_num
    · rw [one_mul, Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _)]
      rcases (norm_nonneg x).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero, min_self, neg_zero, inv_zero]
      · have h3 : Real.log ‖x‖⁻¹ ≤ ‖x‖⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
        rw [Real.log_inv] at h3
        rcases min_choice (Real.log ‖x‖) 0 with h4 | h4
        · rw [h4]
          linarith only [h3]
        · rw [h4, neg_zero]
          exact (inv_pos.2 h0).le
    · exact ((Real.measurable_log.comp measurable_norm).min measurable_const).aestronglyMeasurable
  refine (h1.add h2).congr (ae_of_all _ fun x => ?_)
  change Real.log (max ‖x‖ 1) + min (Real.log ‖x‖) 0 = Real.log ‖x‖
  rcases le_total ‖x‖ 1 with h | h
  · rw [max_eq_right h, Real.log_one, zero_add,
      min_eq_left (Real.log_nonpos (norm_nonneg x) h)]
  · rw [max_eq_left h, min_eq_right (Real.log_nonneg h), add_zero]

private lemma potential_kernel_locallyIntegrable : LocallyIntegrable potential_kernel volume :=
  potential_log_locallyIntegrable.smul ((2 * Real.pi)⁻¹)

private lemma potential_log_regular {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (potential_N f) ∧
      ∀ i, potential_D i (potential_N f) = potential_N (potential_D i f) :=
  potential_conv_regular potential_kernel_locallyIntegrable hf hc

/-- For a smooth kernel the derivative can be moved from the test function to the kernel. -/
private lemma potential_move {z : Plane} {K f : Plane → ℝ} (hK : ContDiff ℝ ∞ K)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y, 2 < ‖y - z‖ → f y = 0) (i : Fin 2) (x : Plane) :
    ∫ y, K (x - y) * potential_D i f y = ∫ y, potential_D i K (x - y) * f y := by
  have h1 := congrFun ((potential_conv_regular hK.continuous.locallyIntegrable hf
    (potential_support hs)).2 i) x
  have h2 := potential_differentiate_avg hf.continuous hs hK 1 1 i x
  simp only [one_mul, potential_avg, one_smul] at h2
  exact h1.symm.trans h2

/-! ### The regularized logarithm -/

/-- The regularized kernel `(4π)⁻¹ log(|w|² + ε²)`. -/
private def potential_reg (e : ℝ) (w : Plane) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.log (‖w‖ ^ 2 + e ^ 2)

private lemma potential_reg_pos {e : ℝ} (he : 0 < e) (w : Plane) : 0 < ‖w‖ ^ 2 + e ^ 2 := by
  positivity

private lemma potential_reg_smooth {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (potential_reg e) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).log
    fun w => (potential_reg_pos he w).ne')

private lemma potential_hasFDerivAt_sq (e : ℝ) (w : Plane) :
    HasFDerivAt (fun v : Plane => ‖v‖ ^ 2 + e ^ 2) (2 • innerSL ℝ w) w :=
  (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const _

private lemma potential_inner_basis (w : Plane) (i : Fin 2) : ⟪w, basisVec i⟫_ℝ = w i := by
  rw [inner_eq]
  fin_cases i <;> simp

private lemma potential_reg_first {e : ℝ} (he : 0 < e) (i : Fin 2) :
    potential_D i (potential_reg e)
      = fun w => (4 * Real.pi)⁻¹ * ((‖w‖ ^ 2 + e ^ 2)⁻¹ * (2 * w i)) := by
  funext w
  have h1 : HasFDerivAt (potential_reg e)
      ((4 * Real.pi)⁻¹ • ((‖w‖ ^ 2 + e ^ 2)⁻¹ • (2 • innerSL ℝ w))) w :=
    ((potential_hasFDerivAt_sq e w).log (potential_reg_pos he w).ne').const_mul _
  rw [potential_D, h1.fderiv]
  change (4 * Real.pi)⁻¹ * ((‖w‖ ^ 2 + e ^ 2)⁻¹ * (2 • ⟪w, basisVec i⟫_ℝ)) = _
  rw [potential_inner_basis, nsmul_eq_mul]
  norm_num

private lemma potential_reg_second {e : ℝ} (he : 0 < e) (i : Fin 2) (w : Plane) :
    potential_D i (potential_D i (potential_reg e)) w
      = (4 * Real.pi)⁻¹ * (2 * (‖w‖ ^ 2 + e ^ 2)⁻¹
        - 4 * (w i) ^ 2 * ((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹) := by
  have hq := (potential_reg_pos he w).ne'
  have h1 : HasFDerivAt (fun v : Plane => (‖v‖ ^ 2 + e ^ 2)⁻¹)
      ((-((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ w)) w :=
    (hasDerivAt_inv hq).comp_hasFDerivAt w (potential_hasFDerivAt_sq e w)
  have h2 : HasFDerivAt (fun v : Plane => 2 * v i)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.const_mul 2
  have h3 := (h1.mul h2).const_mul ((4 * Real.pi)⁻¹)
  have h4 : HasFDerivAt (fun v : Plane => (4 * Real.pi)⁻¹ * ((‖v‖ ^ 2 + e ^ 2)⁻¹ * (2 * v i)))
      _ w := h3
  rw [potential_reg_first he i, potential_D, h4.fderiv]
  change (4 * Real.pi)⁻¹ * ((‖w‖ ^ 2 + e ^ 2)⁻¹ * (2 * basisVec i i)
    + 2 * w i * (-((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹ * (2 • ⟪w, basisVec i⟫_ℝ))) = _
  have h5 : basisVec i i = 1 := by fin_cases i <;> simp
  rw [potential_inner_basis, h5, nsmul_eq_mul]
  push_cast
  ring

private lemma potential_reg_laplacian {e : ℝ} (he : 0 < e) (w : Plane) :
    potential_D 0 (potential_D 0 (potential_reg e)) w
      + potential_D 1 (potential_D 1 (potential_reg e)) w
      = Real.pi⁻¹ * (e ^ 2 * ((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹) := by
  have hq := (potential_reg_pos he w).ne'
  have hp := Real.pi_pos.ne'
  rw [potential_reg_second he, potential_reg_second he]
  have h1 : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (norm_sq_eq w).symm
  have h2 : (‖w‖ ^ 2 + e ^ 2)⁻¹ = (‖w‖ ^ 2 + e ^ 2) * ((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹ := by
    field_simp
  have h3 : (4 * Real.pi)⁻¹ = 1 / 4 * Real.pi⁻¹ := by
    rw [mul_inv]
    norm_num
  rw [h2, h3]
  linear_combination (-(Real.pi⁻¹ * ((‖w‖ ^ 2 + e ^ 2) ^ 2)⁻¹)) * h1

/-- The mass of the profile of the approximate identity. -/
private lemma potential_mass :
    Integrable (fun v : Plane => ((1 + ‖v‖ ^ 2) ^ 2)⁻¹) volume ∧
      ∫ v : Plane, ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ = Real.pi := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(1 / 2) * (1 + y ^ 2)⁻¹)
      (y * ((1 + y ^ 2) ^ 2)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 := (h1.fun_inv (by positivity : (1 + y ^ 2) ≠ 0)).const_mul (-(1 / 2))
    refine h2.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hlim : Tendsto (fun y : ℝ => -(1 / 2) * (1 + y ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => 1 + y ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun y : ℝ => (1 + y ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h1
    simpa only [mul_zero] using h2.const_mul (-(1 / 2) : ℝ)
  have hint : ∫ y in Ioi (0 : ℝ), y * ((1 + y ^ 2) ^ 2)⁻¹ = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun y hy => mul_nonneg (le_of_lt hy) (by positivity)) hlim]
    norm_num
  have hball : (volume : Measure Plane).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have hval : ∫ v : Plane, ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ = Real.pi := by
    rw [integral_fun_norm_addHaar (volume : Measure Plane) (fun r => ((1 + r ^ 2) ^ 2)⁻¹),
      hball, show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin]
    simp only [show 2 - 1 = 1 from rfl, pow_one, smul_eq_mul, nsmul_eq_mul]
    rw [hint]
    push_cast
    ring
  refine ⟨?_, hval⟩
  by_contra hn
  rw [integral_undef hn] at hval
  exact Real.pi_pos.ne hval

/-- The approximate identity. -/
private lemma potential_identity {f : Plane → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (x : Plane) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hlim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, Real.pi⁻¹ * (e n ^ 2 * ((‖x - y‖ ^ 2 + e n ^ 2) ^ 2)⁻¹) * f y) atTop
      (𝓝 (f x)) := by
  obtain ⟨hmi, hm⟩ := potential_mass
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf
  have heq : ∀ n, ∫ y, Real.pi⁻¹ * (e n ^ 2 * ((‖x - y‖ ^ 2 + e n ^ 2) ^ 2)⁻¹) * f y
      = ∫ v : Plane, Real.pi⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * f (x - e n • v) := by
    intro n
    have hen := he n
    let F : Plane → ℝ := fun t =>
      Real.pi⁻¹ * (e n ^ 2 * ((‖t‖ ^ 2 + e n ^ 2) ^ 2)⁻¹) * f (x - t)
    have h1 : ∫ y, Real.pi⁻¹ * (e n ^ 2 * ((‖x - y‖ ^ 2 + e n ^ 2) ^ 2)⁻¹) * f y = ∫ t, F t := by
      rw [← integral_sub_left_eq_self F volume x]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [F, sub_sub_cancel]
    have h2 := Measure.integral_comp_smul (volume : Measure Plane) F (e n)
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos hen 2)), smul_eq_mul] at h2
    have h3 : ∫ t, F t = e n ^ 2 * ∫ v, F (e n • v) := by
      rw [h2, ← mul_assoc, mul_inv_cancel₀ (pow_pos hen 2).ne', one_mul]
    rw [h1, h3, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [F]
    have h4 : ‖e n • v‖ ^ 2 + e n ^ 2 = e n ^ 2 * (1 + ‖v‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hen.le]
      ring
    have h5 : e n ^ 2 * (e n ^ 2 * ((e n ^ 2 * (1 + ‖v‖ ^ 2)) ^ 2)⁻¹) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      have := hen.ne'
      field_simp
    rw [h4]
    linear_combination (Real.pi⁻¹ * f (x - e n • v)) * h5
  simp only [heq]
  have hval : ∫ v : Plane, Real.pi⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * f x = f x := by
    rw [integral_mul_const, integral_const_mul, hm, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
  rw [← hval]
  have hcw : Continuous fun v : Plane => Real.pi⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ :=
    continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀
      fun v => (pow_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖v‖)) 2).ne')
  refine tendsto_integral_of_dominated_convergence
    (fun v => Real.pi⁻¹ * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ * B) (fun n => ?_)
    ((hmi.const_mul _).mul_const B) (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · have hl : Continuous fun v : Plane => x - e n • v := by fun_prop
    exact (hcw.mul (hf.comp hl)).aestronglyMeasurable
  · have hpi := Real.pi_pos
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  · refine Tendsto.const_mul _ ?_
    have h1 : Tendsto (fun n => x - e n • v) atTop (𝓝 (x - (0 : ℝ) • v)) :=
      tendsto_const_nhds.sub (hlim.smul_const v)
    rw [zero_smul, sub_zero] at h1
    exact (hf.tendsto x).comp h1

/-- The regularized kernels converge to the logarithmic kernel under the integral. -/
private lemma potential_reg_tendsto {h : Plane → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (x : Plane) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he1 : ∀ n, e n ≤ 1)
    (hlim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, potential_reg (e n) (x - y) * h y) atTop (𝓝 (potential_N h x)) := by
  have hconv : ∀ k : Plane → ℝ, ∫ y, k (x - y) * h y = ∫ t, k t * h (x - t) := fun k => by
    rw [← integral_sub_left_eq_self (fun t => k t * h (x - t)) volume x]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [sub_sub_cancel]
  have hN : potential_N h x = ∫ t, potential_kernel t * h (x - t) := hconv potential_kernel
  rw [hN]
  simp only [hconv]
  let b : Plane → ℝ := fun t => |potential_kernel t| + Real.log (1 + ‖t‖ ^ 2)
  have hb : LocallyIntegrable b volume := by
    have h1 : LocallyIntegrable (fun t : Plane => |potential_kernel t|) volume :=
      fun y => by
        obtain ⟨s, hs, hi⟩ := potential_kernel_locallyIntegrable y
        exact ⟨s, hs, hi.norm⟩
    have h2 : Continuous fun t : Plane => Real.log (1 + ‖t‖ ^ 2) :=
      (continuous_const.add (continuous_norm.pow 2)).log
        fun t => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖t‖)).ne'
    exact h1.add h2.locallyIntegrable
  have hbound : Integrable (fun t => b t * |h (x - t)|) volume :=
    HasCompactSupport.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (f := b) (g := fun y => |h y|) hc.norm hb hh.abs x
  have hhx : Continuous fun t => h (x - t) := hh.comp (continuous_const.sub continuous_id)
  have hne : ∀ᵐ t : Plane ∂volume, t ≠ 0 := by
    have h1 : ({(0 : Plane)}ᶜ : Set Plane) ∈ ae (volume : Measure Plane) :=
      compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [h1] with t ht using ht
  refine tendsto_integral_of_dominated_convergence (fun t => b t * |h (x - t)|)
    (fun n => ((potential_reg_smooth (he n)).continuous.mul hhx).aestronglyMeasurable) hbound
    (fun n => ?_) ?_
  · filter_upwards [hne] with t ht
    have hr : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.2 ht) 2
    have hen := he n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hk : potential_kernel t = (4 * Real.pi)⁻¹ * Real.log (‖t‖ ^ 2) := by
      rw [potential_kernel, Real.log_pow]
      push_cast
      rw [mul_inv, mul_inv]
      ring
    have hp0 : 0 ≤ (4 * Real.pi)⁻¹ := by have := Real.pi_pos; positivity
    have hp1 : (4 * Real.pi)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith only [Real.pi_gt_three])
    have h1 : Real.log (‖t‖ ^ 2) ≤ Real.log (‖t‖ ^ 2 + e n ^ 2) :=
      Real.log_le_log hr (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : Real.log (‖t‖ ^ 2 + e n ^ 2) ≤ Real.log (1 + ‖t‖ ^ 2) := by
      refine Real.log_le_log (by positivity) ?_
      have h3 : e n ^ 2 ≤ 1 := pow_le_one₀ hen.le (he1 n)
      linarith only [h3]
    have h0 : 0 ≤ Real.log (1 + ‖t‖ ^ 2) := Real.log_nonneg (by linarith only [hr])
    have h3 : (4 * Real.pi)⁻¹ * Real.log (1 + ‖t‖ ^ 2) ≤ Real.log (1 + ‖t‖ ^ 2) :=
      mul_le_of_le_one_left h0 hp1
    have h4 := mul_le_mul_of_nonneg_left h1 hp0
    have h5 := mul_le_mul_of_nonneg_left h2 hp0
    rw [← hk] at h4
    change |(4 * Real.pi)⁻¹ * Real.log (‖t‖ ^ 2 + e n ^ 2)|
      ≤ |potential_kernel t| + Real.log (1 + ‖t‖ ^ 2)
    rw [abs_le]
    constructor
    · linarith only [h4, h0, neg_abs_le (potential_kernel t)]
    · linarith only [h5, h3, abs_nonneg (potential_kernel t)]
  · filter_upwards [hne] with t ht
    have hr : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.2 ht) 2
    refine Tendsto.mul_const _ ?_
    have h1 : Tendsto (fun n => ‖t‖ ^ 2 + e n ^ 2) atTop (𝓝 (‖t‖ ^ 2 + 0 ^ 2)) :=
      (hlim.pow 2).const_add _
    rw [zero_pow two_ne_zero, add_zero] at h1
    have h2 := ((Real.continuousAt_log hr.ne').tendsto.comp h1).const_mul ((4 * Real.pi)⁻¹)
    have hk : (4 * Real.pi)⁻¹ * Real.log (‖t‖ ^ 2) = potential_kernel t := by
      rw [potential_kernel, Real.log_pow]
      push_cast
      rw [mul_inv, mul_inv]
      ring
    rw [hk] at h2
    exact h2

private lemma potential_fundamental {z : Plane} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ y, 2 < ‖y - z‖ → f y = 0) (x : Plane) :
    potential_N (potential_D 0 (potential_D 0 f)) x +
      potential_N (potential_D 1 (potential_D 1 f)) x = f x := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [e]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : ∀ i, ContDiff ℝ ∞ (potential_D i f) := fun i => potential_smooth_D hf i
  have hsd : ∀ i, ∀ y, 2 < ‖y - z‖ → potential_D i f y = 0 := fun i => potential_support_D hs i
  have h1 : ∀ i, Tendsto (fun n => ∫ y, potential_reg (e n) (x - y)
      * potential_D i (potential_D i f) y) atTop
      (𝓝 (potential_N (potential_D i (potential_D i f)) x)) := fun i =>
    potential_reg_tendsto (potential_smooth_D (hd i) i).continuous
      (potential_support (potential_support_D (hsd i) i)) x he he1 hlim
  have h2 := potential_identity hf.continuous (potential_support hs) x he hlim
  have h3 : ∀ n, (∫ y, potential_reg (e n) (x - y) * potential_D 0 (potential_D 0 f) y)
      + ∫ y, potential_reg (e n) (x - y) * potential_D 1 (potential_D 1 f) y
      = ∫ y, Real.pi⁻¹ * (e n ^ 2 * ((‖x - y‖ ^ 2 + e n ^ 2) ^ 2)⁻¹) * f y := by
    intro n
    have hK := potential_reg_smooth (he n)
    have hmove : ∀ i, ∫ y, potential_reg (e n) (x - y) * potential_D i (potential_D i f) y
        = ∫ y, potential_D i (potential_D i (potential_reg (e n))) (x - y) * f y := fun i =>
      (potential_move hK (hd i) (hsd i) i x).trans
        (potential_move (potential_smooth_D hK i) hf hs i x)
    have hl : Continuous fun y : Plane => x - y := by fun_prop
    have hint : ∀ i, Integrable
        (fun y => potential_D i (potential_D i (potential_reg (e n))) (x - y) * f y) volume :=
      fun i => potential_integrable_mul hf.continuous hs
        ((potential_smooth_D (potential_smooth_D hK i) i).continuous.comp hl)
    rw [hmove 0, hmove 1, ← integral_add (hint 0) (hint 1)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change potential_D 0 (potential_D 0 (potential_reg (e n))) (x - y) * f y
      + potential_D 1 (potential_D 1 (potential_reg (e n))) (x - y) * f y = _
    rw [← add_mul, potential_reg_laplacian (he n)]
  have h4 := (h1 0).add (h1 1)
  simp only [h3] at h4
  exact tendsto_nhds_unique h4 h2

private lemma potential_poisson {z : Plane} {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y, 2 < ‖y - z‖ → f y = 0) :
    ContDiff ℝ ∞ (potential_N f) ∧
      (∀ x, Δ (potential_N f) x = f x) ∧
      (∀ x, potential_D 0 (potential_D 0 (potential_N f)) x +
        potential_D 1 (potential_D 1 (potential_N f)) x = f x) := by
  have hc := potential_support hs
  obtain ⟨hN, hd⟩ := potential_log_regular hf hc
  have hd' (i j : Fin 2) :
      potential_D i (potential_D j (potential_N f)) =
        potential_N (potential_D i (potential_D j f)) := by
    rw [hd j]
    exact (potential_log_regular (potential_smooth_D hf j)
      (potential_support (potential_support_D hs j))).2 i
  have ht (x : Plane) :
      potential_D 0 (potential_D 0 (potential_N f)) x +
        potential_D 1 (potential_D 1 (potential_N f)) x = f x := by
    rw [hd' 0 0, hd' 1 1]
    exact potential_fundamental hf hs x
  refine ⟨hN, ?_, ht⟩
  intro x
  exact (potential_trace hN x).trans (ht x)

/-- For a test function `f` with mean zero and support in a disc of radius two there is a smooth
potential `N` with `ΔN = f` whose second derivatives are integrable, are bounded in `L²` by the norm
of `f`, and decay like the third power of the distance. The constant is universal. -/
theorem exists_potential :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Plane) (f : Plane → ℝ), ContDiff ℝ ∞ f →
      (∀ x, 2 < ‖x - z‖ → f x = 0) → ∫ x, f x = 0 →
      ∃ N : Plane → ℝ, ContDiff ℝ ∞ N ∧ (∀ x, Δ N x = f x) ∧
        (∀ i j, Integrable (secondPartial i j N) volume) ∧
        (∀ i j, ∫ x, secondPartial i j N x ^ 2 ≤ C * ∫ x, f x ^ 2) ∧
        (∀ i j x, 4 ≤ ‖x - z‖ →
          |secondPartial i j N x| ≤ C * ‖x - z‖⁻¹ ^ 3 * ∫ y, |f y|) := by
  obtain ⟨C, hC, hfar⟩ := potential_far
  refine ⟨max 1 C, lt_of_lt_of_le hC (le_max_right _ _), ?_⟩
  intro z f hf hs hzero
  obtain ⟨hN, hΔ, ht⟩ := potential_poisson hf hs
  let N := potential_N f
  let I := ∫ y, |f y|
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg _)
  have hM : 0 ≤ C * I := mul_nonneg hC.le hI
  have h₁ (i : Fin 2) : ContDiff ℝ ∞ (potential_D i N) :=
    potential_smooth_D hN i
  have h₂ (i j : Fin 2) : ContDiff ℝ ∞ (potential_D i (potential_D j N)) :=
    potential_smooth_D (h₁ j) i
  have h₃ (i j k : Fin 2) :
      ContDiff ℝ ∞ (potential_D i (potential_D j (potential_D k N))) :=
    potential_smooth_D (h₂ j k) i
  have far := hfar z f hf.continuous hs hzero
  have b₁ (i : Fin 2) : ∃ A : ℝ, ∀ x, ‖potential_D i N x‖ ≤ A :=
    potential_bounded (z := z) (M := C * I) (h₁ i).continuous
      (fun x hx => (far x hx).1 i)
  have decay₂ (i j : Fin 2) (x : Plane) (hx : 4 ≤ ‖x - z‖) :
      |potential_D i (potential_D j N) x| ≤ (C * I) * ‖x - z‖⁻¹ ^ 3 := by
    calc
      _ ≤ C * ‖x - z‖⁻¹ ^ 3 * I := (far x hx).2.1 i j
      _ = _ := by ring
  have decay₃ (i j k : Fin 2) (x : Plane) (hx : 4 ≤ ‖x - z‖) :
      |potential_D i (potential_D j (potential_D k N)) x| ≤
        (C * I) * ‖x - z‖⁻¹ ^ 3 := by
    calc
      _ ≤ C * ‖x - z‖⁻¹ ^ 3 * I := (far x hx).2.2 i j k
      _ = _ := by ring
  have b₂ (i j : Fin 2) : ∃ A : ℝ, ∀ x, ‖potential_D i (potential_D j N) x‖ ≤ A :=
    potential_bounded_tail (h₂ i j).continuous hM (decay₂ i j)
  have hi₂ (i j : Fin 2) : Integrable (potential_D i (potential_D j N)) volume :=
    potential_integrable_tail (h₂ i j).continuous (decay₂ i j)
  have hi₃ (i j k : Fin 2) :
      Integrable (potential_D i (potential_D j (potential_D k N))) volume :=
    potential_integrable_tail (h₃ i j k).continuous (decay₃ i j k)
  have henergy := potential_energy hN ht b₁ b₂ hi₂ hi₃
  refine ⟨N, hN, hΔ, hi₂, ?_, ?_⟩
  · intro i j
    have hn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
    exact (henergy i j).trans (le_mul_of_one_le_left hn (le_max_left _ _))
  · intro i j x hx
    have hw : 0 ≤ ‖x - z‖⁻¹ ^ 3 := by positivity
    exact ((far x hx).2.1 i j).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) hw) hI)

end NestedVortices
