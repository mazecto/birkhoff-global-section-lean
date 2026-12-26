import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_IsReebTrajectory_apply_not_mem_range_of_apply_zero
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reeb
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_exists_periodicOrbit_time_change_of_reebOrbit
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformly_loop_of_period_le
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_of_homotopy
import Theorems.Thm_HryniewiczCriterion_exists_pos_isLinkingNumber_zero_of_disk_near
import Theorems.Thm_HryniewiczCriterion_gaussLinkingIntegral_symm

section




namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff NNReal Real
open HryniewiczCriterion (R4 hamiltonianVectorField)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl


/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def tnbTo : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def tnbOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem tnb_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (tnbOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x tnbOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]


private theorem tnb_liou_ham (H : V 1 → ℝ) (x : V 1) : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  rw [tnb_liouville, tnbW_anti, tnbW_ham, neg_neg]

/-- Bootstrapping for autonomous equations. -/
private theorem tr_contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ n : ℕ, ContDiff ℝ n f → ContDiff ℝ n g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt)
  | succ n ih =>
    have hd : deriv f = g := funext fun t => (hf t).deriv
    have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (n : ℕ∞ω))
    push_cast
    refine h.2 ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact hg n ih

private theorem tr_contDiff_hvf {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x => HryniewiczCriterion.partialDeriv H x i := fun i =>
    (hH.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact (h 3).neg
  · exact h 2

private theorem tr_contDiff_orbit {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : HryniewiczCriterion.PeriodicOrbit H) :
    ContDiff ℝ ∞ P.x :=
  tr_contDiff_of_hasDerivAt P.trajectory.1 fun n hn => ((tr_contDiff_hvf hH).of_le (by exact_mod_cast le_top)).comp hn

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem range_subset_aux {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x ⊆ Set.range P.x := by
  rintro _ ⟨τ, rfl⟩
  by_contra hne
  have hy : IsReebTrajectory H fun s => Q.x (s + τ) :=
    ⟨fun t => Q.mem _, fun t => (Q.hasDerivAt (t + τ)).comp_add_const t τ⟩
  have := IsReebTrajectory.apply_not_mem_range_of_apply_zero hH P hy (by simpa using hne) (τ₀ - τ)
  exact this (by simpa using h)

private theorem range_eq_aux {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x = Set.range P.x := by
  refine (range_subset_aux hH P Q τ₀ h).antisymm ?_
  obtain ⟨τ, hτ⟩ := h
  exact range_subset_aux hH Q P τ ⟨τ₀, hτ.symm⟩

private theorem isCompact_range_aux {n : ℕ} {H : V n → ℝ} (P : ReebOrbit H) : IsCompact (Set.range P.x) := by
  have hc : Continuous P.x := continuous_iff_continuousAt.2 fun t => (P.hasDerivAt t).continuousAt
  have hp : Function.Periodic P.x P.T := P.periodic
  rw [← hp.image_uIcc P.T_pos.ne' 0]
  exact isCompact_uIcc.image hc

end FiniteEnergyPlane

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem gl_dot4_self_nonneg (u : R4) : 0 ≤ dot4 u u := by
  simp only [dot4, Fin.sum_univ_four]
  nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
    mul_self_nonneg (u 3)]

private theorem gl_euclidNorm_sq (u : R4) : euclidNorm u ^ 2 = dot4 u u :=
  Real.sq_sqrt (gl_dot4_self_nonneg u)

private theorem gl_dot4_self_pos {u : R4} (hu : u ≠ 0) : 0 < dot4 u u := by
  rcases (gl_dot4_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu
    have h0 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
      have := h.symm; simp only [dot4, Fin.sum_univ_four] at this; nlinarith
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2),
      sq_nonneg (u 3)]

private theorem gl_euclidNorm_pos {u : R4} (hu : u ≠ 0) : 0 < euclidNorm u :=
  Real.sqrt_pos.2 (gl_dot4_self_pos hu)

private theorem gl_dot4_comm (x y : R4) : dot4 x y = dot4 y x := by
  simp only [dot4, Fin.sum_univ_four]; ring

private theorem gl_dot4_add_left (x y v : R4) : dot4 (x + y) v = dot4 x v + dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.add_apply]; ring

private theorem gl_dot4_sub_left (x y v : R4) : dot4 (x - y) v = dot4 x v - dot4 y v := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_left (c : ℝ) (x v : R4) : dot4 (c • x) v = c * dot4 x v := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_sub_right (v x y : R4) : dot4 v (x - y) = dot4 v x - dot4 v y := by
  simp only [dot4, Fin.sum_univ_four, Pi.sub_apply]; ring

private theorem gl_dot4_smul_right (c : ℝ) (v x : R4) : dot4 v (c • x) = c * dot4 v x := by
  simp only [dot4, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

private theorem gl_dot4_zero_right (v : R4) : dot4 v 0 = 0 := by
  simp [dot4]

private theorem gl_eq_of_dot4_sub {x y : R4} (h : dot4 (x - y) (x - y) = 0) : x = y := by
  by_contra hne
  exact (gl_dot4_self_pos (sub_ne_zero.2 hne)).ne' h

private theorem gl_dot4_self_of_unit {y : R4} (hy : euclidNorm y = 1) : dot4 y y = 1 := by
  rw [← gl_euclidNorm_sq, hy]; norm_num

private theorem gl_eq_of_dot4_eq_one {y N : R4} (hy : dot4 y y = 1) (hN : dot4 N N = 1)
    (h : dot4 y N = 1) : y = N := by
  apply gl_eq_of_dot4_sub
  rw [gl_dot4_sub_left, gl_dot4_sub_right, gl_dot4_sub_right, gl_dot4_comm N y, hy, hN, h]
  ring

private theorem gl_contDiff_dot4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → R4} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n fun p => dot4 (x p) (y p) := by
  have hx' := fun i => contDiff_pi.1 hx i
  have hy' := fun i => contDiff_pi.1 hy i
  simp only [dot4, Fin.sum_univ_four]
  exact ((((hx' 0).mul (hy' 0)).add ((hx' 1).mul (hy' 1))).add ((hx' 2).mul (hy' 2))).add
    ((hx' 3).mul (hy' 3))

private theorem gl_contDiff_stereo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (N : R4) {y : E → R4} (hy : ContDiff ℝ n y) (hne : ∀ p, 1 - dot4 (y p) N ≠ 0) :
    ContDiff ℝ n fun p => stereographicFrom N (y p) := by
  simp only [stereographicFrom]
  exact ((contDiff_const.sub (gl_contDiff_dot4 hy contDiff_const)).inv hne).smul
    (hy.sub ((gl_contDiff_dot4 hy contDiff_const).smul contDiff_const))

private theorem gl_stereo_dot_N {N : R4} (hN : dot4 N N = 1) (y : R4) :
    dot4 (stereographicFrom N y) N = 0 := by
  simp only [stereographicFrom, gl_dot4_smul_left, gl_dot4_sub_left, hN]; ring

private theorem gl_stereo_inv {N y : R4} (hN : dot4 N N = 1) (hy : dot4 y y = 1) (hk : dot4 y N ≠ 1) :
    y = (dot4 (stereographicFrom N y) (stereographicFrom N y) + 1)⁻¹ •
      ((2 : ℝ) • stereographicFrom N y +
        (dot4 (stereographicFrom N y) (stereographicFrom N y) - 1) • N) := by
  obtain ⟨k, hkeq⟩ : ∃ k, dot4 y N = k := ⟨_, rfl⟩
  rw [hkeq] at hk
  have h1k : 1 - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have hst : stereographicFrom N y = (1 - k)⁻¹ • (y - k • N) := by
    rw [stereographicFrom, hkeq]
  have hpp : dot4 (stereographicFrom N y) (stereographicFrom N y) = (1 + k) / (1 - k) := by
    rw [hst]
    simp only [gl_dot4_smul_left, gl_dot4_smul_right, gl_dot4_sub_left,
      gl_dot4_sub_right, hy, hN, gl_dot4_comm N y, hkeq]
    field_simp
    ring
  rw [hpp, hst]
  have h2 : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by field_simp; ring
  rw [h2]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

private theorem gl_stereo_injective {N y₁ y₂ : R4} (hN : dot4 N N = 1) (hy₁ : dot4 y₁ y₁ = 1)
    (hy₂ : dot4 y₂ y₂ = 1) (hk₁ : dot4 y₁ N ≠ 1) (hk₂ : dot4 y₂ N ≠ 1)
    (h : stereographicFrom N y₁ = stereographicFrom N y₂) : y₁ = y₂ := by
  rw [gl_stereo_inv hN hy₁ hk₁, gl_stereo_inv hN hy₂ hk₂, h]

private theorem tw_one_sub_dot_ne {N y : R4} (hN : euclidNorm N = 1) (hy : euclidNorm y = 1) (hyN : y ≠ N) :
    1 - dot4 y N ≠ 0 := fun h0 =>
  hyN (gl_eq_of_dot4_eq_one (gl_dot4_self_of_unit hy) (gl_dot4_self_of_unit hN) (by linarith))

private theorem tw_stereo_ne {N y₁ y₂ : R4} (hN : euclidNorm N = 1) (hy₁ : euclidNorm y₁ = 1)
    (hy₂ : euclidNorm y₂ = 1) (h₁ : y₁ ≠ N) (h₂ : y₂ ≠ N) (hne : y₁ ≠ y₂) :
    stereographicFrom N y₁ ≠ stereographicFrom N y₂ := fun h =>
  hne (gl_stereo_injective (gl_dot4_self_of_unit hN) (gl_dot4_self_of_unit hy₁)
    (gl_dot4_self_of_unit hy₂) (fun e => (tw_one_sub_dot_ne hN hy₁ h₁) (by rw [e]; ring))
    (fun e => (tw_one_sub_dot_ne hN hy₂ h₂) (by rw [e]; ring)) h)

private theorem gl_euclidNorm_smul (c : ℝ) (v : R4) : euclidNorm (c • v) = |c| * euclidNorm v := by
  have h : dot4 (c • v) (c • v) = c ^ 2 * dot4 v v := by
    rw [gl_dot4_smul_left, gl_dot4_smul_right]; ring
  rw [euclidNorm, euclidNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem gl_euclidNorm_normalize {v : R4} (hv : v ≠ 0) : euclidNorm (radialNormalize v) = 1 := by
  have hp := gl_euclidNorm_pos hv
  rw [radialNormalize, gl_euclidNorm_smul, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']

private theorem gl_eq_smul_of_normalize {v y : R4} (hv : v ≠ 0) (h : radialNormalize v = y) :
    v = euclidNorm v • y := by
  rw [← h, radialNormalize, smul_smul, mul_inv_cancel₀ (gl_euclidNorm_pos hv).ne', one_smul]

private theorem sf_contDiff_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E → R4} (hy : ContDiff ℝ 2 y) (hne : ∀ p, y p ≠ 0) :
    ContDiff ℝ 2 fun p => radialNormalize (y p) := by
  have hd : ContDiff ℝ 2 fun p => dot4 (y p) (y p) := gl_contDiff_dot4 hy hy
  have hs : ContDiff ℝ 2 fun p => euclidNorm (y p) :=
    hd.sqrt fun p => (gl_dot4_self_pos (hne p)).ne'
  exact (hs.inv fun p => (gl_euclidNorm_pos (hne p)).ne').smul hy

end HryniewiczCriterion

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4 radialNormalize euclidNorm Plane circlePoint orbitLoop)

private theorem cc_proj (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V 1) (x : V 1) (hx : x ∈ energySurface H)
    (hy : y ≠ 0) (h : radialNormalize (toR4 y) = radialNormalize (toR4 x)) : proj H y = x := by
  have hx0 : toR4 x ≠ 0 := by
    intro h0
    have h1 : x = 0 := congrArg ofR4 h0
    have := hH.2.2 x hx
    rw [h1, map_zero] at this
    exact lt_irrefl _ this
  have hy0 : toR4 y ≠ 0 := fun h0 => hy (congrArg ofR4 h0)
  have h1 := HryniewiczCriterion.gl_eq_smul_of_normalize hy0 h
  rw [radialNormalize, smul_smul] at h1
  have h2 : y = (euclidNorm (toR4 y) * (euclidNorm (toR4 x))⁻¹) • x := congrArg ofR4 h1
  rw [h2]
  exact proj_smul_eq_of_mem_energySurface H hH x hx _
    (mul_pos (HryniewiczCriterion.gl_euclidNorm_pos hy0) (inv_pos.2 (HryniewiczCriterion.gl_euclidNorm_pos hx0)))

/-- An orbit with the same image as a prime orbit and no larger period is a shift of it. -/
private theorem cc_same (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H) (hP : P.IsPrime)
    (hQT : Q.T ≤ P.T) (hr : Set.range Q.x = Set.range P.x) : ∃ d, ∀ t, Q.x (Q.T * t) = P.x (P.T * t + d) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_reeb H hH
  obtain ⟨d, hd⟩ : Q.x 0 ∈ Set.range P.x := hr ▸ ⟨0, rfl⟩
  have huniq : ∀ (x y : ℝ → V 1), (∀ t, HasDerivAt x (reeb H (x t)) t) → (∀ t, x t ∈ energySurface H) →
      (∀ t, HasDerivAt y (reeb H (y t)) t) → (∀ t, y t ∈ energySurface H) → x 0 = y 0 → x = y := by
    intro x y hx hxS hy hyS h0
    exact ODE_solution_unique_univ (v := fun _ => reeb H) (s := fun _ => energySurface H) (t₀ := 0)
      (fun _ => hK) (fun t => ⟨hx t, hxS t⟩) (fun t => ⟨hy t, hyS t⟩) h0
  have h1 : Q.x = fun t => P.x (t + d) := huniq _ _ Q.hasDerivAt Q.mem
    (fun t => (P.hasDerivAt _).comp_add_const t d) (fun t => P.mem _) (by simpa using hd.symm)
  have hT : Q.T = P.T := by
    refine hQT.antisymm (le_of_not_gt fun hlt => ?_)
    have h2 : (fun t => P.x (t + Q.T)) = P.x := huniq _ _ (fun t => (P.hasDerivAt _).comp_add_const t _)
      (fun t => P.mem _) P.hasDerivAt P.mem (by
        have h3 := Q.periodic (-d)
        rw [h1] at h3
        simp only [zero_add]
        simpa [add_comm, add_left_comm] using h3)
    exact hP Q.T Q.T_pos hlt (by simpa using congrFun h2 0)
  exact ⟨d, fun t => by rw [h1, hT]⟩

/-- `Plane → ℂ` as a continuous linear map. -/
private noncomputable def tnI : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

private theorem tnI_apply (p : Plane) : tnI p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [tnI]

private theorem tnI_normSq (p : Plane) : ‖tnI p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, tnI_apply, Complex.normSq_mk]; ring

private theorem cc_circle (t : ℝ) : tnI (circlePoint t) = ccwLoop 1 t := by
  rw [tnI_apply]
  unfold ccwLoop
  rw [Complex.ofReal_one, one_mul]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

private theorem cc_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 2 f := by
  exact_mod_cast contDiff_infty.1 h 2

private theorem cc_contra {γ β : ℝ → R4} {n : ℤ} (hn : n ≠ 0) (h : HryniewiczCriterion.IsLinkingNumber γ β n)
    (h0 : HryniewiczCriterion.IsLinkingNumber β γ 0 ∧ ContDiff ℝ 2 β ∧ ContDiff ℝ 2 γ ∧ (∀ s, euclidNorm (β s) = 1) ∧
      (∀ s, euclidNorm (γ s) = 1) ∧ ∀ s t, β s ≠ γ t) : False := by
  obtain ⟨⟨⟨N, hN, hNm⟩, hI⟩, hβs, hγs, hβu, hγu, hne⟩ := h0
  have e1 := hI N hN hNm
  have e2 := h.2 N hN fun s => ⟨(hNm s).2, (hNm s).1⟩
  have e3 := HryniewiczCriterion.gaussLinkingIntegral_symm N β γ (hβs.of_le (by norm_num)) (hγs.of_le (by norm_num))
    hβu hγu hne hN hNm
  rw [← e3, e1] at e2
  exact hn (by exact_mod_cast e2.symm)

private theorem cc_param (y : ℝ → R4) (T T' : ℝ) (σ : ℝ → ℝ) (hσs : ContDiff ℝ 2 σ)
    (hσp : ∀ t, σ (t + T') = σ t + T) (hyT : ∀ t, y (t + T) = y t) (hys : ContDiff ℝ 2 y) (hy0 : ∀ t, y t ≠ 0)
    (γ : ℝ → R4) (hγs : ContDiff ℝ 2 γ) (hγper : ∀ t, γ (t + 1) = γ t) (hγu : ∀ t, euclidNorm (γ t) = 1)
    (hm : ∀ τ t, radialNormalize (y τ) ≠ γ t)
    (hL0 : HryniewiczCriterion.IsLinkingNumber (fun s => radialNormalize (y (T * s))) γ 0)
    (β : ℝ → R4) (hβ : ∀ s, β s = radialNormalize (y (σ (T' * s)))) :
    HryniewiczCriterion.IsLinkingNumber β γ 0 ∧ ContDiff ℝ 2 β ∧ ContDiff ℝ 2 γ ∧
      (∀ s, euclidNorm (β s) = 1) ∧ (∀ s, euclidNorm (γ s) = 1) ∧ ∀ s t, β s ≠ γ t := by
  have hχs : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  let θ : ℝ × ℝ → ℝ := fun p =>
    (1 - Real.smoothTransition p.1) * (T * p.2) + Real.smoothTransition p.1 * σ (T' * p.2)
  have hθ : ContDiff ℝ 2 θ := by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 := hχs.comp contDiff_fst
    have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => σ (T' * p.2) := hσs.comp (contDiff_const.mul contDiff_snd)
    exact ((contDiff_const.sub h1).mul (contDiff_const.mul contDiff_snd)).add (h1.mul h2)
  have hyθ : ContDiff ℝ 2 fun p => y (θ p) := hys.comp hθ
  have hFs : ContDiff ℝ 2 fun p => radialNormalize (y (θ p)) :=
    HryniewiczCriterion.sf_contDiff_normalize hyθ fun p => hy0 _
  have hθp : ∀ τ s, θ (τ, s + 1) = θ (τ, s) + T := fun τ s => by
    have h1 : σ (T' * (s + 1)) = σ (T' * s) + T := by rw [mul_add, mul_one, hσp]
    simp only [θ, h1]
    ring
  have hF0 : (fun s => radialNormalize (y (θ (0, s)))) = fun s => radialNormalize (y (T * s)) := by
    funext s; simp [θ]
  have hF1 : (fun s => radialNormalize (y (θ (1, s)))) = β := by
    funext s; rw [hβ]; simp [θ]
  have hF1s : ContDiff ℝ 2 β := by
    rw [← hF1]; exact hFs.comp (contDiff_const.prodMk contDiff_id)
  have hu : ∀ t, euclidNorm (radialNormalize (y t)) = 1 := fun t => HryniewiczCriterion.gl_euclidNorm_normalize (hy0 t)
  have hL1 := HryniewiczCriterion.isLinkingNumber_of_homotopy (fun τ s => radialNormalize (y (θ (τ, s)))) γ hFs hγs
    (fun τ s => by simp only [hθp, hyT]) hγper (fun τ s => hu _) hγu (fun τ s t => hm _ t) 0
    (by simp only [hF0]; exact hL0)
  simp only [hF1] at hL1
  exact ⟨hL1, hF1s, hγs, fun s => by rw [hβ]; exact hu _, hγu, fun s t => by rw [hβ]; exact hm _ t⟩

private theorem cc_link (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R) (Q₀ : ReebOrbit H) (hdisj : ∀ τ, Q₀.x τ ∉ Set.range P.x) :
    ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q₀.x (Q₀.T * t)‖ ≤ δ) → False := by
  have hS : HryniewiczCriterion.IsStrictlyStarShapedLevel (fun x => H (ofR4 x)) :=
    (periodicOrbit_bridge (fun x => H (ofR4 x))).1.1 hH
  obtain ⟨R, σ, hσs, -, hσ0, hσp, hRx, -⟩ := exists_periodicOrbit_time_change_of_reebOrbit H hH Q₀
  have hRim : R.image ≠ P'.image := by
    intro h
    refine hdisj (σ 0) ?_
    rw [hPP', ← hRx 0]
    have h1 : R.x 0 ∈ P'.image := h ▸ ⟨0, rfl⟩
    obtain ⟨τ, hτ⟩ := h1
    exact ⟨τ, by show ofR4 (P'.x τ) = ofR4 (R.x 0); rw [hτ]⟩
  obtain ⟨n, hn, hlk⟩ := hlink R hRim
  have hS0 : ∀ x ∈ energySurface H, toR4 x ≠ 0 := fun x hx h0 => by
    have h1 : x = 0 := congrArg ofR4 h0
    have := hH.2.2 x hx
    rw [h1, map_zero] at this
    exact lt_irrefl _ this
  have hP'S : ∀ τ, ofR4 (P'.x τ) ∈ energySurface H := fun τ => P'.trajectory.2 τ
  have hP'0 : ∀ τ, P'.x τ ≠ 0 := fun τ => hS0 _ (hP'S τ)
  -- the loop of `P'`
  set γ : ℝ → R4 := orbitLoop P' with hγdef
  have hγs : ContDiff ℝ 2 γ := by
    have h1 : ContDiff ℝ 2 fun s : ℝ => P'.x (P'.T * s) :=
      (cc_two (tr_contDiff_orbit hS.1 P')).comp (contDiff_const.mul contDiff_id)
    exact HryniewiczCriterion.sf_contDiff_normalize h1 fun s => hP'0 _
  have hγper : ∀ t, γ (t + 1) = γ t := fun t => by
    simp only [hγdef, orbitLoop, mul_add, mul_one, P'.periodic]
  have hγu : ∀ t, euclidNorm (γ t) = 1 := fun t => HryniewiczCriterion.gl_euclidNorm_normalize (hP'0 _)
  have hmiss : ∀ (y : V 1), y ≠ 0 → proj H y ∉ Set.range P.x → ∀ t, radialNormalize (toR4 y) ≠ γ t := by
    intro y hy hp t h
    have h1 := cc_proj H hH y (ofR4 (P'.x (P'.T * t))) (hP'S _) hy h
    exact hp (by rw [h1, hPP']; exact ⟨P'.T * t, rfl⟩)
  have hQne : ∀ τ, Q₀.x τ ≠ 0 := fun τ h => hS0 _ (Q₀.mem τ) (congrArg toR4 h)
  have hQpr : ∀ τ, proj H (Q₀.x τ) ∉ Set.range P.x := fun τ => by
    have := proj_smul_eq_of_mem_energySurface H hH (Q₀.x τ) (Q₀.mem τ) 1 one_pos
    rw [one_smul] at this
    rw [this]; exact hdisj τ
  have hQs : ContDiff ℝ 2 fun τ => toR4 (Q₀.x τ) :=
    tnbTo.contDiff.comp (cc_two (ReebOrbit.contDiff_x H hH Q₀))
  -- the linking number of the loop of `Q₀`
  obtain ⟨δ, hδ0, hLK⟩ := HryniewiczCriterion.exists_pos_isLinkingNumber_zero_of_disk_near
    (fun s => toR4 (Q₀.x (Q₀.T * s))) γ (hQs.comp (contDiff_const.mul contDiff_id)) hγs
    (fun s => by simp only [mul_add, mul_one, Q₀.periodic]) hγper (fun s => hS0 _ (Q₀.mem _)) hγu
    (fun s t => hmiss _ (hQne _) (hQpr _) t)
  refine ⟨δ, hδ0, fun D hDs hDm hj => ?_⟩
  have hL0 := hLK (fun v => toR4 (D (tnI v)))
    (tnbTo.contDiff.comp ((cc_two hDs).comp tnI.contDiff))
    (fun v hv => by
      have hv' : tnI v ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖tnI v‖ ^ 2 ≤ 1 := by rw [tnI_normSq]; exact hv
        nlinarith [norm_nonneg (tnI v)]
      obtain ⟨h1, h2⟩ := hDm _ hv'
      exact ⟨fun h0 => h1 (congrArg ofR4 h0), hmiss _ h1 h2⟩)
    (fun s => by rw [cc_circle]; exact hj s)
  have hL1 := cc_param (fun τ => toR4 (Q₀.x τ)) Q₀.T R.T σ (cc_two hσs) hσp (fun t => by simp only [Q₀.periodic]) hQs
    (fun τ => hS0 _ (Q₀.mem τ)) γ hγs hγper hγu (fun τ t => hmiss _ (hQne _) (hQpr _) t) hL0 (orbitLoop R)
    (fun s => by simp only [← hRx]; rfl)
  exact cc_contra hn hlk hL1

private theorem exists_pos_forall_disk_boundary_near_of_links_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε := by
  classical
  by_contra hcon
  push_neg at hcon
  choose D hDs hDm Q hQT c hcl hfar using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, Q₀, hT, hun⟩ := exists_subseq_tendstoUniformly_loop_of_period_le H hH Q c P.T hQT
  have hQ₀T : Q₀.T ≤ P.T := le_of_tendsto' hT fun j => hQT _
  -- the boundary loops converge to the loop of `Q₀`
  have hnear : ∀ δ > 0, ∃ j, ∀ t, ‖D (φ j) (ccwLoop 1 t) - Q₀.x (Q₀.T * t)‖ ≤ δ := by
    intro δ hδ0
    obtain ⟨j, h1, h2⟩ := ((Metric.tendstoUniformly_iff.1 hun (δ / 2) (half_pos hδ0)).and
      ((hδ.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hδ0)))).exists
    refine ⟨j, fun t => ?_⟩
    have h3 := hcl (φ j) t
    have h4 := h1 t
    rw [dist_comm, dist_eq_norm] at h4
    have h5 := norm_add_le (D (φ j) (ccwLoop 1 t) - (Q (φ j)).x ((Q (φ j)).T * t + c (φ j)))
      ((Q (φ j)).x ((Q (φ j)).T * t + c (φ j)) - Q₀.x (Q₀.T * t))
    rw [sub_add_sub_cancel] at h5
    have h6 : 1 / ((φ j : ℝ) + 1) < δ / 2 := h2
    linarith
  by_cases hr : Set.range Q₀.x = Set.range P.x
  · obtain ⟨d, hd⟩ := cc_same H hH P Q₀ hP hQ₀T hr
    obtain ⟨j, hj⟩ := hnear ε hε
    obtain ⟨t, ht⟩ := hfar (φ j) d
    have := hj t
    rw [hd t] at this
    exact absurd ht (not_lt.2 this)
  have hdisj : ∀ τ, Q₀.x τ ∉ Set.range P.x := fun τ h => hr (range_eq_aux hH P Q₀ τ h)
  obtain ⟨δ, hδ0, hLK⟩ := cc_link H hH P P' hPP' hlink Q₀ hdisj
  obtain ⟨j, hj⟩ := hnear δ hδ0
  exact hLK (D (φ j)) (hDs _) (hDm _) hj

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε :=
  exists_pos_forall_disk_boundary_near_of_links_aux H hH P hP P' hP' hPP' hlink ε hε

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Disks in the complement of an orbit that links all others (Hryniewicz (2014), § 3.3). Let `P` be a prime periodic orbit of the
strictly star-shaped level of `H` (given also as the orbit `P'` of the Hamiltonian flow) such that every periodic orbit with
another image links `P` non-trivially. For every `ε > 0` there is `δ > 0` with the following property: if a smooth disk in
`ℝ⁴ \ {0}` misses the cone over the image of `P` and its boundary loop is `δ`-close to a parametrized periodic orbit of period at
most `P.T`, then the boundary loop is `ε`-close to a parametrization of `P`. -/
theorem exists_pos_forall_disk_boundary_near_of_links (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (P' : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hP' : P'.IsPrime)
    (hPP' : Set.range P.x = Set.range (fun τ => ofR4 (P'.x τ)))
    (hlink : ∀ R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)), R.image ≠ P'.image →
      HryniewiczCriterion.LinksNontrivially P' R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ D : ℂ → V 1, ContDiff ℝ ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 ∧ proj H (D z) ∉ Set.range P.x) →
      ∀ Q : ReebOrbit H, Q.T ≤ P.T → ∀ c : ℝ,
        (∀ t : ℝ, ‖D (ccwLoop 1 t) - Q.x (Q.T * t + c)‖ ≤ δ) →
        ∃ d : ℝ, ∀ t : ℝ, ‖D (ccwLoop 1 t) - P.x (P.T * t + d)‖ ≤ ε := by
  first
  | exact _root_.solution H hH P hP P' hP' hPP' hlink ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
