import Definitions.Def_FiniteEnergyPlane_OpenBook
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff
import Theorems.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded
import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_hasDerivAt_unitaryFrame_apply_of_linearized
import Theorems.Thm_FiniteEnergyPlane_exists_unitaryXiFrame_hasXiLoopWind_iff
import Theorems.Thm_FiniteEnergyPlane_asympOp_frame_bridge
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Theorems.Thm_FiniteEnergyPlane_isAsymptoticEigen_apply_ne_zero_of_unitaryXiFrame
import Theorems.Thm_FiniteEnergyPlane_exists_angle_gain_of_isCZAtLeast_three
import Theorems.Thm_FiniteEnergyPlane_exists_page_direction_of_hasAsymptoticEigenvector
import Theorems.Thm_FiniteEnergyPlane_exists_homeomorph_of_norm_fderiv_sub_id_le
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_exists_hit_of_isPlaneOpenBook_of_isCZAtLeast
import Theorems.Thm_FiniteEnergyPlane_isProperEmbedding_proj_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_hasAsymptoticEigenvector_hasXiLoopWind_one_of_isFastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_fiberwise_inverse
import Theorems.Thm_FiniteEnergyPlane_exists_adapted_tube
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_crossing_time
import Theorems.Thm_FiniteEnergyPlane_exists_uniform_rotation_near_invariant_plane
import Theorems.Thm_FiniteEnergyPlane_exists_phase_function_of_global_section
import Theorems.Thm_FiniteEnergyPlane_even_level_symmetry
import Theorems.Thm_FiniteEnergyPlane_neg_apply_add_half_ne_smul_of_even
import Theorems.Thm_FiniteEnergyPlane_proj_ne_neg_proj_of_isFastPlane

section


set_option autoImplicit false

set_option autoImplicit false

section
 open MeasureTheory Metric Filter Topology
 open scoped ContDiff ENNReal Real
 open FiniteEnergyPlane
set_option linter.unusedSimpArgs false
private def ka_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

private def ka_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

private theorem ka_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((ka_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold ka_sig; split_ifs <;> rfl

private theorem ka_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sig (ka_sig k) = k := by
  ext
  rw [ka_sig_val, ka_sig_val]
  split_ifs <;> omega

private theorem ka_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn (ka_sig k) = - ka_sgn k := by
  unfold ka_sgn
  rw [ka_sig_val]
  split_ifs <;> (try norm_num) <;> omega

private theorem ka_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sgn k * ka_sgn k = 1 := by
  unfold ka_sgn; split_ifs <;> norm_num

private def ka_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm ka_sig ka_sig_sig

private theorem ka_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : ka_sigE n k = ka_sig k := rfl

private theorem ka_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = ka_sgn k * v (ka_sig k) := by
  unfold j0 ka_sgn ka_sig
  split_ifs <;> simp

private theorem ka_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [ka_j0_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  simp only [Pi.neg_apply]
  have := ka_sgn_sq k
  linear_combination (-(v k)) * this

private theorem ka_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [ka_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem ka_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [ka_j0_apply, Pi.add_apply]; ring

private theorem ka_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem ka_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [ka_dot_comm, ka_dot_smul_right, ka_dot_comm]

private theorem ka_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [ka_dot_comm, ka_dot_add_right, ka_dot_comm, ka_dot_comm u]

private theorem ka_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

private theorem ka_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [ka_dot_comm, ka_dot_neg_right, ka_dot_comm]

private theorem ka_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (ka_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [ka_sigE_apply, ka_j0_apply, ka_sig_sig, ka_sgn_sig]
  ring

private theorem ka_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [ka_dot_j0_left, ka_j0_j0, ka_dot_neg_right, neg_neg]

private theorem ka_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := ka_dot_j0_left u u
  rw [ka_dot_comm] at this
  linarith

private theorem ka_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

private theorem ka_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [ka_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem ka_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [ka_dot_j0_j0, ka_fderiv_eq_dot, ka_dot_comm]

private theorem ka_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [ka_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [ka_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, ka_fderiv_eq_dot, ka_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [ka_j0_smul, ka_j0_j0, ka_dot_smul_left, ka_dot_neg_left,
      ← ka_fderiv_eq_dot, hw]; ring

private theorem ka_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [ka_j0_add, ka_dot_add_left]
private theorem ka_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [ka_dot_add_right]
private theorem ka_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [ka_j0_smul, ka_dot_smul_left]
private theorem ka_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [ka_dot_smul_right]
private theorem ka_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [ka_dot_j0_left, ka_dot_comm]
private theorem ka_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := ka_om_anti u u; linarith

private theorem ka_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

 open scoped ContDiff Topology
private theorem ka_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => ka_sgn k * v (ka_sig k) := by
    funext v; exact ka_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (ka_sig k))

private theorem ka_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

private theorem ka_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (ka_dH_contDiff H hH).clm_apply contDiff_const

private theorem ka_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := ka_j0_contDiff.comp (ka_grad_contDiff H hH)

private theorem ka_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp ka_j0_contDiff).smul contDiff_const

private theorem ka_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (ka_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [ka_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (ka_hamVF_contDiff H hH.1).contDiffAt

namespace KAo
 open FiniteEnergyPlane
variable {n : ℕ}
/-- `j0` as a continuous linear map. -/
private noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := ka_j0_add, map_smul' := ka_j0_smul }

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def omegaL : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

private theorem omegaL_apply (u v : V n) : omegaL u v = omega0 u v := by
  simp [omegaL, omega0, dot, ContinuousLinearMap.sum_apply, j0L]

end KAo
end

section
namespace FiniteEnergyPlane
section TNBB
 open Set Filter Topology Metric
 open scoped ContDiff NNReal Real
 open HryniewiczCriterion (R4)
end TNBB
section TNBD
 open Set Filter Topology Metric MeasureTheory
 open scoped ContDiff NNReal Real ENNReal
private theorem tnb_ne_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    x ≠ 0 := by
  rintro rfl
  have := hH.2.2 _ hx
  rw [map_zero] at this
  exact lt_irrefl _ this

private theorem tnb_proj_self (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    proj H x = x := by
  simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos

/-- The radial projection has derivative the identity on `T_x S`. -/
private theorem tnb_proj_fderiv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1)
    {v : V 1} (hv : fderiv ℝ H x v = 0) : fderiv ℝ (proj H) x v = v := by
  have hne := tnb_ne_zero H hH hx
  have hself := tnb_proj_self H hH hx
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) x :=
    ((contDiffAt_aCoord_proj H hH x hne).2.differentiableAt (by simp)).hasFDerivAt
  have hp' : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) (proj H x) := by rw [hself]; exact hp
  have hH' : HasFDerivAt H (fderiv ℝ H x) (proj H x) := by
    rw [hself]; exact (hH.1.differentiable (by simp) x).hasFDerivAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hne
  have h1 : (fderiv ℝ (proj H) x).comp (fderiv ℝ (proj H) x) = fderiv ℝ (proj H) x := by
    refine HasFDerivAt.unique ((hp'.comp x hp).congr_of_eventuallyEq ?_) hp
    filter_upwards [hnear] with y hy
    exact (tnb_proj_self H hH (proj_mem_energySurface H hH y hy)).symm
  have h2 : (fderiv ℝ H x).comp (fderiv ℝ (proj H) x) = 0 := by
    refine HasFDerivAt.unique ((hH'.comp x hp).congr_of_eventuallyEq
      (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
    filter_upwards [hnear] with y hy
    exact (proj_mem_energySurface H hH y hy).symm
  have h3 : fderiv ℝ (proj H) x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun L => L v) h1
  obtain ⟨c, hc⟩ := (fderiv_proj_eq_zero_iff H hH x hne _).1 h3
  have h4 : fderiv ℝ H x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, hv, sub_zero]
    exact congrArg (fun L => L v) h2
  rw [hc, map_smul, smul_eq_mul] at h4
  have h5 : c = 0 := (mul_eq_zero.1 h4).resolve_right (hH.2.2 x hx).ne'
  rw [h5, zero_smul] at hc
  exact sub_eq_zero.1 hc

section
variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e N : ℂ → V 1) (ρ : ℝ)
  (he : IsEmbeddedDisk H e ρ) (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
  (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
include hH he hN
end
end TNBD
section TNBE2
 open Set Filter Topology Metric
 open scoped ContDiff NNReal Real
end TNBE2
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
section inv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
/-- local inverse of a smooth map with injective derivative between spaces of equal dimension -/
private theorem ob_local_inv (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ContDiffAt ℝ ∞ h.symm (f a) := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f a).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] F) a := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f a := by ext v; rfl
    rw [this]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hf.toOpenPartialHomeomorph f hL (by simp), hf.mem_toOpenPartialHomeomorph_source hL (by simp),
    hf.toOpenPartialHomeomorph_coe hL (by simp), ?_⟩
  exact hf.to_localInverse hL (by simp)

end inv
section flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- the flow of a bounded, globally Lipschitz smooth field -/
private theorem ob_flow {X : E → E} (hX : ContDiff ℝ ∞ X) {K : ℝ≥0} (hK : LipschitzWith K X) {B : ℝ} (hB : ∀ y, ‖X y‖ ≤ B) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ t (γ 0) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose Φ' hΦ hu using fun x => existsUnique_integralCurve_of_lipschitzWith_of_bounded hK hB x
  have huniq : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ' (γ 0) t := fun γ hγ t =>
    congrFun (hu (γ 0) γ ⟨rfl, hγ⟩) t
  have hbound : ∀ x y t, dist (Φ' x t) (Φ' y t) ≤ dist x y * Real.exp (K * |t|) := by
    have hpos : ∀ (Z : E → E) (_ : LipschitzWith K Z) (γ δ : ℝ → E), (∀ t, HasDerivAt γ (Z (γ t)) t) →
        (∀ t, HasDerivAt δ (Z (δ t)) t) → ∀ t ≥ 0, dist (γ t) (δ t) ≤ dist (γ 0) (δ 0) * Real.exp (K * t) := by
      intro Z hZ γ δ h1 h2 t ht
      have := dist_le_of_trajectories_ODE (v := fun _ => Z) (K := K) (a := 0) (b := t) (δ := dist (γ 0) (δ 0)) (fun _ => hZ)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt) (fun s _ => (h1 s).hasDerivWithinAt)
        (fun s _ => (h2 s).continuousAt.continuousWithinAt) (fun s _ => (h2 s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
      simpa using this
    intro x y t
    rcases le_total 0 t with ht | ht
    · have := hpos X hK _ _ (hΦ x).2 (hΦ y).2 t ht
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonneg ht]
    · have hn : ∀ z s, HasDerivAt (fun s => Φ' z (-s)) ((fun w => -X w) (Φ' z (-s))) s := fun z s => by
        exact (((hΦ z).2 (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have := hpos (fun w => -X w) hK.neg _ _ (hn x) (hn y) (-t) (by linarith)
      simp only [neg_neg, neg_zero] at this
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonpos ht]
  have hc : Continuous (fun p : ℝ × E => Φ' p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : ℝ × E => dist p.2 x₀ * Real.exp (K * |p.1|) + dist (Φ' x₀ p.1) (Φ' x₀ t₀)) (𝓝 (t₀, x₀))
        (𝓝 (dist x₀ x₀ * Real.exp (K * |t₀|) + dist (Φ' x₀ t₀) (Φ' x₀ t₀))) := by
      have : Continuous (Φ' x₀) := continuous_iff_continuousAt.2 fun t => ((hΦ x₀).2 t).continuousAt
      exact Continuous.tendsto (by fun_prop) (t₀, x₀)
    simp only [dist_self, zero_mul, zero_add] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
    exact (dist_triangle _ (Φ' x₀ p.1) _).trans (add_le_add_left (hbound _ _ _) _)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => Φ' p.2 p.1) :=
    FlowCalculus.contDiff_complete_solution_family (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hc
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t
  refine ⟨fun t x => Φ' x t, hs, fun x => (hΦ x).1, fun s t x => ?_, fun t x => (hΦ x).2 t,
    FlowCalculus.smooth_flow_spatial_derivative_injective (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hs
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t, huniq⟩
  have := huniq (fun s => Φ' x (s + t)) (fun s => ((hΦ x).2 (s + t)).comp_add_const s t) s
  simpa using this.symm

end flow
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- fibrewise inverse of a family of increasing maps of the line close to the identity -/
private theorem ob_fibre_inv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ p u, 0 < deriv (fun u => f (p, u)) u)
    (hC : ∀ p, ∃ C, ∀ u, |f (p, u) - u| ≤ C) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p w, f (p, g (p, w)) = w) ∧ ∀ p u, g (p, f (p, u)) = u := by
  exact exists_contDiff_fiberwise_inverse hf hd hC

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- a smooth cut-off of the identity of the line -/
private theorem ob_sat : ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ r, |r| ≤ 1 → S r = r) ∧ (∀ r, 2 ≤ |r| → S r = 0) ∧ (∀ r, |S r| ≤ 2) ∧
    ∃ K : ℝ≥0, LipschitzWith K S := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : ContDiff ℝ ∞ fun r => b r * r := b.contDiff.mul contDiff_id
  refine ⟨fun r => b r * r, hs, fun r hr => ?_, fun r hr => ?_, fun r => ?_, ?_⟩
  · change b r * r = r
    rw [b.one_of_mem_closedBall (by simpa using hr), one_mul]
  · change b r * r = 0
    rw [b.zero_of_le_dist (by simpa using hr), zero_mul]
  · change |b r * r| ≤ 2
    rcases le_or_gt 2 |r| with h | h
    · rw [b.zero_of_le_dist (by simpa using h), zero_mul, abs_zero]; norm_num
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      nlinarith [b.le_one (x := r), b.nonneg (x := r), abs_nonneg r]
  · exact hs.lipschitzWith_of_hasCompactSupport (b.hasCompactSupport.mul_right) (by simp)

/-- `f` has period `1` in the first two variables -/
private def Per2 {F : Type*} (f : ℝ × ℝ × ℝ → F) : Prop :=
  (∀ t x r, f (t + 1, x, r) = f (t, x, r)) ∧ ∀ t x r, f (t, x + 1, r) = f (t, x, r)

private theorem Per2.int {F : Type*} {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (m n : ℤ) (t x r : ℝ) : f (t + m, x + n, r) = f (t, x, r) := by
  have h1 : Function.Periodic (fun t => f (t, x + n, r)) 1 := fun t => h.1 t _ r
  have h2 : Function.Periodic (fun x => f (t, x, r)) 1 := fun x => h.2 t x r
  have a := h1.int_mul m t
  have b := h2.int_mul n x
  simp only [mul_one] at a b
  rw [a, b]

private theorem Per2.fract {F : Type*} {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (t x r : ℝ) : f (Int.fract t, Int.fract x, r) = f (t, x, r) := by
  have := h.int ⌊t⌋ ⌊x⌋ (Int.fract t) (Int.fract x) r
  rw [Int.fract_add_floor, Int.fract_add_floor] at this
  exact this.symm

private theorem Per2.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ × ℝ → F} (h : Per2 f) :
    Per2 (fderiv ℝ f) := by
  constructor
  · intro t x r
    have : (fun p : ℝ × ℝ × ℝ => f (p + (1, 0, 0))) = f := by
      ext ⟨t, x, r⟩; simpa using h.1 t x r
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, x, r)) (1, 0, 0)
    rw [this] at h2
    simpa using h2.symm
  · intro t x r
    have : (fun p : ℝ × ℝ × ℝ => f (p + (0, 1, 0))) = f := by
      ext ⟨t, x, r⟩; simpa using h.2 t x r
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, x, r)) (0, 1, 0)
    rw [this] at h2
    simpa using h2.symm

/-- Winding of a doubly periodic field near its invariant torus: if the solutions on `r = 0` gain in `x` at a definite rate,
then so do all solutions of the field cut off near `r = 0`. -/
private theorem ob_gain {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hP : Per2 X) {c : ℝ} (h0 : ∀ t x, (X (t, x, 0)).1 = c ∧ (X (t, x, 0)).2.2 = 0)
    (hpos : ∀ t, 0 < (X (t, 0, 0)).2.1) {ρ C : ℝ} (hρ : 0 < ρ)
    (hgain : ∀ (t₀ : ℝ) (x : ℝ → ℝ), (∀ s, HasDerivAt x (X (t₀ + c * s, x s, 0)).2.1 s) → ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : S 0 = 0) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0} (hK : LipschitzWith K₀ S) :
    ∃ ε₀ > 0, ∃ N > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ (K : ℝ≥0) (B : ℝ), LipschitzWith K (fun p : ℝ × ℝ × ℝ => X (p.1, p.2.1, ε * S (p.2.2 / ε))) ∧
        ∀ p : ℝ × ℝ × ℝ, ‖X (p.1, p.2.1, ε * S (p.2.2 / ε))‖ ≤ B) ∧
      (∀ t r (n : ℤ), 0 < (X (t, n, ε * S (r / ε))).2.1) ∧
      ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (X ((γ s).1, (γ s).2.1, ε * S ((γ s).2.2 / ε))) s) →
        ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1 := by
  exact exists_uniform_rotation_near_invariant_plane hX hP h0 hpos hρ hgain hS hS0 h2 hK

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem ob_p21 {γ : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ d s) : HasDerivAt (fun s => (γ s).2.1) d.2.1 s := by
  simpa using h.hasFDerivAt.snd.fst.hasDerivAt

private theorem ob_p22 {γ : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ d s) : HasDerivAt (fun s => (γ s).2.2) d.2.2 s := by
  simpa using h.hasFDerivAt.snd.snd.hasDerivAt

/-- The crossing time with the plane `x = 0`, for a complete flow on `ℝ³` whose trajectories cross all planes
`x = n` upwards and run through all of them. -/
private theorem ob_sigma {Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hY : ContDiff ℝ ∞ Y) (hP : Per2 Y) {K : ℝ≥0} (hK : LipschitzWith K Y) {B : ℝ}
    (hB : ∀ p, ‖Y p‖ ≤ B) {c : ℝ} (h0 : ∀ t x, (Y (t, x, 0)).1 = c ∧ (Y (t, x, 0)).2.2 = 0)
    (hcr : ∀ t r (n : ℤ), 0 < (Y (t, n, r)).2.1) {N : ℝ} (hN : 0 < N)
    (hg : ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (Y (γ s)) s) → ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1) :
    ∃ (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2) ∧ (∀ p, φ 0 p = p) ∧ (∀ s t p, φ s (φ t p) = φ (s + t) p) ∧
      (∀ t p, HasDerivAt (fun s => φ s p) (Y (φ t p)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ t, HasDerivAt γ (Y (γ t)) t) → ∀ t, γ t = φ t (γ 0)) ∧
      ContDiff ℝ ∞ σ ∧ (∀ s p, σ (φ s p) = σ p + s) ∧ (∀ p, σ p = 0 ↔ p.2.1 = 0) ∧ (∀ p, 0 < σ p ↔ 0 < p.2.1) ∧
      (∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) ∧ ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x := by
  exact exists_contDiff_crossing_time hY hP hK hB h0 hcr hN hg

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- an odd bounded increasing function -/
private noncomputable def obk (x : ℝ) : ℝ := x / (2 * Real.sqrt (1 + x ^ 2))

private theorem obk_smooth : ContDiff ℝ ∞ obk := by
  have h : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  have : ContDiff ℝ ∞ fun x : ℝ => Real.sqrt (1 + x ^ 2) := (contDiff_const.add (contDiff_id.pow 2)).sqrt h
  exact contDiff_id.div (contDiff_const.mul this) fun x => by positivity

private theorem obk_neg (x : ℝ) : obk (-x) = -obk x := by simp [obk, neg_div]

private theorem obk_zero : obk 0 = 0 := by simp [obk]

private theorem obk_abs (x : ℝ) : |obk x| < 1 / 2 := by
  have h : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  rw [obk, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (1 + x ^ 2)), div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem obk_deriv (x : ℝ) : 0 < deriv obk x := by
  have h2 : 0 < 1 + x ^ 2 := by positivity
  have h3 : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x := by
    have := ((hasDerivAt_pow 2 x).const_add 1).sqrt h2.ne'
    simpa using this
  have h4 : HasDerivAt obk _ x := (hasDerivAt_id' x).div (h1.const_mul 2) (by positivity)
  rw [h4.deriv]
  refine div_pos ?_ (by positivity)
  have h5 := Real.sq_sqrt h2.le
  have : 1 * (2 * Real.sqrt (1 + x ^ 2)) - x * (2 * (2 * x / (2 * Real.sqrt (1 + x ^ 2)))) = 2 / Real.sqrt (1 + x ^ 2) := by
    field_simp; rw [h5]; ring
  rw [this]; positivity

private theorem obk_pos {x : ℝ} (h : 0 < x) : 0 < obk x := by unfold obk; positivity

/-- the blending weight -/
private noncomputable def obs (a b : ℝ) : ℝ := Real.smoothTransition (3 * a / (a + b) - 1)

/-- the phase of a point with backward crossing time `a` and forward crossing time `b` -/
private noncomputable def obκ (q : ℝ × ℝ) : ℝ := obk q.1 * (1 - obs q.1 q.2) + (1 - obk q.2) * obs q.1 q.2

private theorem obκ_smooth {q : ℝ × ℝ} (h : 0 < q.1 + q.2) : ContDiffAt ℝ ∞ obκ q := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => obs q.1 q.2) q :=
    Real.smoothTransition.contDiff.contDiffAt.comp q (((contDiffAt_const.mul contDiffAt_fst).div (contDiffAt_fst.add contDiffAt_snd) h.ne').sub contDiffAt_const)
  exact ((obk_smooth.contDiffAt.comp q contDiffAt_fst).mul (contDiffAt_const.sub hs)).add
    ((contDiffAt_const.sub (obk_smooth.contDiffAt.comp q contDiffAt_snd)).mul hs)

private theorem obκ_left {a b : ℝ} (h : 0 < a + b) (h1 : 3 * a ≤ a + b) : obκ (a, b) = obk a := by
  have : obs a b = 0 := Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one h]; exact h1)
  simp [obκ, this]

private theorem obκ_right {a b : ℝ} (h : 0 < a + b) (h1 : 3 * b ≤ a + b) : obκ (a, b) = 1 - obk b := by
  have : obs a b = 1 := Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ h]; linarith)
  simp [obκ, this]

private theorem obκ_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : obκ (a, b) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 ≤ obs a b := Real.smoothTransition.nonneg _
  have h2 : obs a b ≤ 1 := Real.smoothTransition.le_one _
  have h3 := (abs_lt.1 (obk_abs a)).2; have h4 := (abs_lt.1 (obk_abs b)).2
  have h5 := obk_pos ha; have h6 := obk_pos hb
  simp only [obκ]
  rcases h1.lt_or_eq with h | h
  · constructor <;> nlinarith
  · rw [← h]; constructor <;> linarith

private theorem ob_st_deriv (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg

private theorem obκ_deriv {a b : ℝ → ℝ} {a' b' x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) (ha' : 0 < a') (hb' : b' < 0)
    (h0 : 0 ≤ a x) (h1 : 0 ≤ b x) (h : 0 < a x + b x) : 0 < deriv (fun x => obκ (a x, b x)) x := by
  set u := 3 * a x / (a x + b x) - 1 with hu
  have hq : HasDerivAt (fun x => 3 * a x / (a x + b x) - 1) (3 * (a' * b x - a x * b') / (a x + b x) ^ 2) x := by
    refine (((ha.const_mul 3).div (ha.add hb) h.ne').sub_const 1).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hs : HasDerivAt (fun x => obs (a x) (b x)) (deriv Real.smoothTransition u * (3 * (a' * b x - a x * b') / (a x + b x) ^ 2)) x :=
    ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) u).hasDerivAt.comp x hq
  have hka : HasDerivAt (fun x => obk (a x)) (deriv obk (a x) * a') x := ((obk_smooth.differentiable (by simp)) _).hasDerivAt.comp x ha
  have hkb : HasDerivAt (fun x => obk (b x)) (deriv obk (b x) * b') x := ((obk_smooth.differentiable (by simp)) _).hasDerivAt.comp x hb
  have H := (hka.mul (hs.const_sub 1)).add ((hkb.const_sub 1).mul hs)
  have H' : HasDerivAt (fun x => obκ (a x, b x)) _ x := H
  rw [H'.deriv]
  have s0 : 0 ≤ obs (a x) (b x) := Real.smoothTransition.nonneg _
  have s1 : obs (a x) (b x) ≤ 1 := Real.smoothTransition.le_one _
  have k1 := (abs_lt.1 (obk_abs (a x))).2; have k2 := (abs_lt.1 (obk_abs (b x))).2
  have d1 := mul_pos (obk_deriv (a x)) ha'
  have d2 := mul_neg_of_pos_of_neg (obk_deriv (b x)) hb'
  set T := deriv Real.smoothTransition u * (3 * (a' * b x - a x * b') / (a x + b x) ^ 2) with hT
  have hT0 : 0 ≤ T := by
    refine mul_nonneg (ob_st_deriv _) (div_nonneg ?_ (by positivity))
    nlinarith [mul_nonneg ha'.le h1, mul_nonneg h0 (neg_nonneg.2 hb'.le)]
  have : 0 < deriv obk (a x) * a' * (1 - obs (a x) (b x)) + -(deriv obk (b x) * b') * obs (a x) (b x) := by
    rcases s1.lt_or_eq with h | h
    · nlinarith [mul_pos d1 (sub_pos.2 h), mul_nonneg (neg_nonneg.2 d2.le) s0]
    · rw [h]; nlinarith
  nlinarith [mul_nonneg hT0 (by linarith : 0 ≤ 1 - obk (b x) - obk (a x))]

/-- the phase function near the invariant torus -/
private theorem ob_phase {σ : ℝ × ℝ × ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h0 : ∀ p, σ p = 0 ↔ p.2.1 = 0) (hp : ∀ p, 0 < σ p ↔ 0 < p.2.1)
    (hper : ∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) (hd : ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x) :
    ∃ Kh : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ Kh ∧
      (∀ t x r, 0 ≤ x → x < 1 → Kh (t, x, r) = obκ (σ (t, x, r), -σ (t, x - 1, r))) ∧
      (∀ t x r, Kh (t, x + 1, r) = Kh (t, x, r) + 1) ∧ (∀ t x r, Kh (t + 1, x, r) = Kh (t, x, r)) ∧
      (∀ t x r, |Kh (t, x, r) - x| ≤ 1) ∧ (∀ t r, Kh (t, 0, r) = 0) ∧
      ∃ ε > 0, ∀ t x r, |r| ≤ ε → 0 < deriv (fun x => Kh (t, x, r)) x := by
  have hneg : ∀ p, p.2.1 < 0 → σ p < 0 := fun p h => by
    rcases lt_trichotomy (σ p) 0 with h1 | h1 | h1
    · exact h1
    · exact absurd ((h0 p).1 h1) h.ne
    · exact absurd ((hp p).1 h1) (by linarith)
  have hnn : ∀ p, 0 ≤ p.2.1 → 0 ≤ σ p := fun p h => by
    rcases h.lt_or_eq with h1 | h1
    · exact ((hp p).2 h1).le
    · exact ((h0 p).2 h1.symm).ge
  let Kh : ℝ × ℝ × ℝ → ℝ := fun p => ⌊p.2.1⌋ + obκ (σ (p.1, p.2.1 - ⌊p.2.1⌋, p.2.2), -σ (p.1, p.2.1 - ⌊p.2.1⌋ - 1, p.2.2))
  have hsh : ∀ e : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => σ (p.1, p.2.1 - e, p.2.2) := fun e =>
    hσ.comp (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd)))
  have hopen : ∀ a b : ℝ, IsOpen {p : ℝ × ℝ × ℝ | a < p.2.1 ∧ p.2.1 < b} := fun a b =>
    isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  -- away from the integers
  have loc1 : ∀ (n : ℤ) (p : ℝ × ℝ × ℝ), (n : ℝ) ≤ p.2.1 → p.2.1 < n + 1 →
      Kh p = n + obκ (σ (p.1, p.2.1 - n, p.2.2), -σ (p.1, p.2.1 - (n + 1), p.2.2)) := fun n p h1 h2 => by
    have : ⌊p.2.1⌋ = n := Int.floor_eq_iff.2 ⟨h1, h2⟩
    simp only [Kh, this, sub_sub]
  -- near the integers
  have loc2 : ∀ (n : ℤ) (t r : ℝ), ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, (n : ℝ), r), Kh p = n + obk (σ (p.1, p.2.1 - n, p.2.2)) := by
    intro n t r
    have c0 : σ (t, (n : ℝ) - n, r) = 0 := (h0 _).2 (sub_self _)
    have c1 : 0 < -σ (t, (n : ℝ) - (n + 1), r) := neg_pos.2 (hneg _ (by simp))
    have c2 : 0 < σ (t, (n : ℝ) - (n - 1), r) := (hp _).2 (by simp)
    have o1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, (n : ℝ), r), 3 * σ (p.1, p.2.1 - n, p.2.2) < σ (p.1, p.2.1 - n, p.2.2) + -σ (p.1, p.2.1 - (n + 1), p.2.2) :=
      (isOpen_lt (continuous_const.mul (hsh n).continuous) ((hsh n).continuous.add (hsh (n + 1)).continuous.neg)).mem_nhds (by
        change 3 * σ (t, (n : ℝ) - n, r) < σ (t, (n : ℝ) - n, r) + -σ (t, (n : ℝ) - (n + 1), r)
        rw [c0]; linarith)
    have o2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, (n : ℝ), r), 3 * -σ (p.1, p.2.1 - n, p.2.2) < σ (p.1, p.2.1 - (n - 1), p.2.2) + -σ (p.1, p.2.1 - n, p.2.2) :=
      (isOpen_lt (continuous_const.mul (hsh n).continuous.neg) ((hsh (n - 1)).continuous.add (hsh n).continuous.neg)).mem_nhds (by
        change 3 * -σ (t, (n : ℝ) - n, r) < σ (t, (n : ℝ) - (n - 1), r) + -σ (t, (n : ℝ) - n, r)
        rw [c0]; linarith)
    have o3 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, (n : ℝ), r), (n : ℝ) - 1 < p.2.1 ∧ p.2.1 < n + 1 :=
      (hopen _ _).mem_nhds
        ⟨by change (n : ℝ) - 1 < n; linarith, by change (n : ℝ) < n + 1; linarith⟩
    filter_upwards [o1, o2, o3] with p h1 h2 h3
    rcases le_or_gt (n : ℝ) p.2.1 with h | h
    · rw [loc1 n p h h3.2]
      have a1 := hnn (p.1, p.2.1 - n, p.2.2) (sub_nonneg.2 h)
      have a2 := hneg (p.1, p.2.1 - (n + 1), p.2.2) (by change p.2.1 - (n + 1) < 0; linarith [h3.2])
      rw [obκ_left (by linarith) h1.le]
    · have := loc1 (n - 1) p (by push_cast; exact h3.1.le) (by push_cast; linarith)
      push_cast at this
      rw [sub_add_cancel] at this
      have a1 := (hp (p.1, p.2.1 - (n - 1), p.2.2)).2 (by change 0 < p.2.1 - (n - 1); linarith [h3.1])
      have a2 := hneg (p.1, p.2.1 - n, p.2.2) (by change p.2.1 - n < 0; linarith)
      rw [this, obκ_right (by linarith) h2.le, obk_neg]; ring
  have hK : ContDiff ℝ ∞ Kh := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t, x, r⟩
    by_cases hx : (⌊x⌋ : ℝ) = x
    · have := loc2 ⌊x⌋ t r
      rw [hx] at this
      exact ((contDiff_const.add (obk_smooth.comp (hsh x))).contDiffAt).congr_of_eventuallyEq this
    · have h1 : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne hx
      have h2 := Int.lt_floor_add_one x
      have a1 := (hp (t, x - ⌊x⌋, r)).2 (sub_pos.2 h1)
      have a2 := hneg (t, x - (⌊x⌋ + 1), r) (by change x - (⌊x⌋ + 1) < 0; linarith)
      have : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (⌊x⌋ : ℝ) + obκ (σ (p.1, p.2.1 - ⌊x⌋, p.2.2), -σ (p.1, p.2.1 - (⌊x⌋ + 1), p.2.2))) (t, x, r) := by
        refine contDiffAt_const.add ?_
        exact ContDiffAt.comp (t, x, r) (g := obκ) (f := fun p : ℝ × ℝ × ℝ => (σ (p.1, p.2.1 - ⌊x⌋, p.2.2), -σ (p.1, p.2.1 - (⌊x⌋ + 1), p.2.2)))
          (obκ_smooth (by change 0 < σ (t, x - ⌊x⌋, r) + -σ (t, x - (⌊x⌋ + 1), r); linarith))
          ((hsh _).contDiffAt.prodMk (hsh _).neg.contDiffAt)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [(hopen ⌊x⌋ (⌊x⌋ + 1)).mem_nhds (show (t, x, r) ∈ {p : ℝ × ℝ × ℝ | (⌊x⌋ : ℝ) < p.2.1 ∧ p.2.1 < ⌊x⌋ + 1} from ⟨h1, h2⟩)] with p hq using loc1 _ p hq.1.le hq.2
  have hx1 : ∀ t x r, Kh (t, x + 1, r) = Kh (t, x, r) + 1 := fun t x r => by
    simp only [Kh, Int.floor_add_one]; push_cast; ring_nf
  have ht1 : ∀ t x r, Kh (t + 1, x, r) = Kh (t, x, r) := fun t x r => by simp only [Kh, hper]
  have hd0 : ∀ t x, 0 < deriv (fun x => Kh (t, x, 0)) x := by
    intro t x
    have hσl : ∀ e x, HasDerivAt (fun x => σ (t, x - e, 0)) (deriv (fun x => σ (t, x, 0)) (x - e)) x := fun e x => by
      have h1 : ContDiff ℝ ∞ fun x => σ (t, x, 0) := hσ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      exact (h1.differentiable (by simp) (x - e)).hasDerivAt.comp_sub_const x e
    have hcl : ContinuousAt (fun x : ℝ => ((t, x, 0) : ℝ × ℝ × ℝ)) x := by fun_prop
    by_cases hx : (⌊x⌋ : ℝ) = x
    · have h1 := loc2 ⌊x⌋ t 0
      rw [hx] at h1
      have h2 : (fun y => Kh (t, y, 0)) =ᶠ[𝓝 x] fun y => x + obk (σ (t, y - x, 0)) := hcl.eventually h1
      rw [h2.deriv_eq]
      have h3 : HasDerivAt (fun y => x + obk (σ (t, y - x, 0))) _ x :=
        (HasDerivAt.comp x (h₂ := obk) ((obk_smooth.differentiable (by simp)) _).hasDerivAt (hσl x x)).const_add x
      rw [h3.deriv]
      exact mul_pos (obk_deriv _) (hd _ _)
    · have h1 : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne hx
      have h2 := Int.lt_floor_add_one x
      have a1 := (hp (t, x - ⌊x⌋, 0)).2 (sub_pos.2 h1)
      have a2 := hneg (t, x - (⌊x⌋ + 1), 0) (by change x - (⌊x⌋ + 1) < 0; linarith)
      have h3 : (fun y => Kh (t, y, 0)) =ᶠ[𝓝 x] fun y => (⌊x⌋ : ℝ) + obκ (σ (t, y - ⌊x⌋, 0), -σ (t, y - (⌊x⌋ + 1), 0)) := by
        filter_upwards [Ioo_mem_nhds h1 h2] with y hy using loc1 _ (t, y, 0) hy.1.le hy.2
      rw [h3.deriv_eq, deriv_const_add]
      exact obκ_deriv (hσl _ x) (hσl _ x).neg (hd _ _) (neg_neg_of_pos (hd _ _)) a1.le (neg_nonneg.2 a2.le) (by linarith)
  refine ⟨Kh, hK, fun t x r h1 h2 => ?_, hx1, ht1, fun t x r => ?_, fun t r => ?_, ?_⟩
  · have := loc1 0 (t, x, r) (by simpa using h1) (by simpa using h2)
    simpa using this
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 := loc1 ⌊x⌋ (t, x, r) h1 h2
    have : obκ (σ (t, x - ⌊x⌋, r), -σ (t, x - (⌊x⌋ + 1), r)) ∈ Icc (0 : ℝ) 1 := by
      have a2 := hneg (t, x - (⌊x⌋ + 1), r) (by change x - (⌊x⌋ + 1) < 0; linarith)
      rcases h1.lt_or_eq with h | h
      · exact Ioo_subset_Icc_self (obκ_mem ((hp _).2 (sub_pos.2 h)) (by linarith))
      · have a1 : σ (t, x - ⌊x⌋, r) = 0 := (h0 _).2 (by change x - ⌊x⌋ = 0; rw [h]; exact sub_self _)
        rw [a1, obκ_left (by linarith) (by linarith), obk_zero]; simp
    rw [h3, abs_le]
    constructor <;> linarith [this.1, this.2]
  · have := (loc2 0 t r).self_of_nhds
    simp only [Int.cast_zero, zero_add, sub_zero] at this
    rw [this, (h0 _).2 rfl, obk_zero]
  · -- positivity for small `r`
    let D : ℝ × ℝ × ℝ → ℝ := fun p => fderiv ℝ Kh p (0, 1, 0)
    have hD : Continuous D := (hK.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDd : ∀ t x r, deriv (fun x => Kh (t, x, r)) x = D (t, x, r) := fun t x r =>
      (HasFDerivAt.comp_hasDerivAt x (f := fun x : ℝ => ((t, x, r) : ℝ × ℝ × ℝ)) (hK.differentiable (by simp) _).hasFDerivAt
        ((hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x r)))).deriv
    have hDP : Per2 D := by
      have h : Per2 (fun p : ℝ × ℝ × ℝ => Kh p - p.2.1) := ⟨fun t x r => by simp [ht1], fun t x r => by simp [hx1]⟩
      have h2 := h.fderiv
      have h3 : ∀ p, fderiv ℝ (fun p : ℝ × ℝ × ℝ => Kh p - p.2.1) p (0, 1, 0) = D p - 1 := fun p => by
        have a := (hK.differentiable (by simp) p).hasFDerivAt.sub ((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
        have a' : HasFDerivAt (fun p : ℝ × ℝ × ℝ => Kh p - p.2.1) _ p := a
        rw [a'.fderiv]; simp [D]
      constructor
      · intro t x r
        have := congrArg (fun L => L (0, 1, 0)) (h2.1 t x r)
        simp only [h3] at this; linarith
      · intro t x r
        have := congrArg (fun L => L (0, 1, 0)) (h2.2 t x r)
        simp only [h3] at this; linarith
    have hU : IsOpen {r : ℝ | ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < D (p.1, p.2, r)} := by
      have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      rw [isOpen_iff_mem_nhds]
      intro r hr
      have := hc.eventually_forall_of_forall_eventually (x₀ := r) (P := fun r p => 0 < D (p.1, p.2, r)) fun p hp =>
        (isOpen_lt continuous_const (hD.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => ((z.2.1, z.2.2, z.1) : ℝ × ℝ × ℝ)))).mem_nhds (hr p hp)
      exact this
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU 0 fun p _ => by rw [← hDd]; exact hd0 _ _
    refine ⟨ε / 2, by positivity, fun t x r hr => ?_⟩
    rw [hDd, ← hDP.fract]
    exact hb (show r ∈ ball (0 : ℝ) ε by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith) (_, _)
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the local inverse is smooth near the image point -/
private theorem ob_local_inv' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiff ℝ ∞ f) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ h.symm y := by
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := a)) hinj
  refine ⟨h, h1, h2, ?_⟩
  have h4 : h.symm (f a) = a := by have := h.left_inv h1; rwa [h2] at this
  have ho : ∀ᶠ x in 𝓝 a, Function.Injective (fderiv ℝ f x) :=
    (hf.continuous_fderiv (by simp)).continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have ho' : ∀ᶠ y in 𝓝 (f a), Function.Injective (fderiv ℝ f (h.symm y)) := by
    have ho2 : ∀ᶠ x in 𝓝 (h.symm (f a)), Function.Injective (fderiv ℝ f x) := by rw [h4]; exact ho
    exact h3.continuousAt.eventually ho2
  have ht : h.target ∈ 𝓝 (f a) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2] at this)
  filter_upwards [ho', ht] with y hy hyt
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f (h.symm y)).toLinearMap hy hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (h.symm y) := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f (h.symm y) := by ext v; rfl
    rw [this, h2]; exact (hf.differentiable (by simp) _).hasFDerivAt
  exact h.contDiffAt_symm hyt hL (by rw [h2]; exact hf.contDiffAt)

/-- a global section `e(ℂ)` of the Reeb flow on `S \ Q` -/
private structure Sec (H : V 1 → ℝ) (Q : Set (V 1)) (Φ : ℝ → V 1 → V 1) (e : ℂ → V 1) : Prop where
  star : IsStrictlyStarShapedLevel H
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ s y, y ∉ Q → Φ s y ∉ Q
  esm : ContDiff ℝ ∞ e
  mem : ∀ z, H (e z) = 1
  nQ : ∀ z, e z ∉ Q
  inj : Function.Injective e
  tr : ∀ z v (β : ℝ), fderiv ℝ e z v + β • reeb H (e z) = 0 → v = 0 ∧ β = 0
  emb : ∀ z₀, ∀ W ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (e z₀), ∀ z, e z ∈ N → z ∈ W
  cl : ∀ y, H y = 1 → y ∉ Q → y ∉ range e → ∃ N ∈ 𝓝 y, ∀ z, e z ∉ N
  fwd : ∀ y, H y = 1 → y ∉ Q → ∃ s > 0, Φ s y ∈ range e
  bwd : ∀ y, H y = 1 → y ∉ Q → ∃ s < 0, Φ s y ∈ range e

private theorem finrank_V1 : Module.finrank ℝ (V 1) = 4 := by simp [V]

private theorem star_ne {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} (h : H y = 1) : y ≠ 0 := by
  rintro rfl; have := hH.2.2 0 h; simp at this

private theorem star_scale {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} {c : ℝ} (hc : 0 < c) (h : H y = 1) (h' : H (c • y) = 1) :
    c = 1 :=
  (hH.2.1 y (star_ne hH h)).unique ⟨hc, h'⟩ ⟨one_pos, by rwa [one_smul]⟩

/-- A smooth curve in the level has velocity in `ker dH`. -/
private theorem star_tangent {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V 1} {f' : E →L[ℝ] V 1} {x : E} (hf : HasFDerivAt f f' x) (h : ∀ x, H (f x) = 1) (v : E) : fderiv ℝ H (f x) (f' v) = 0 := by
  have h1 := ((hH.1.differentiable (by simp)) (f x)).hasFDerivAt.comp x hf
  have h2 : (H ∘ f) = fun _ => 1 := funext h
  rw [h2] at h1
  have := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  exact DFunLike.congr_fun this v

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
/-- `T` is the first positive time at which the trajectory of `y` in the direction `o = ± 1` meets the section -/
private def First (Φ : ℝ → V 1 → V 1) (e : ℂ → V 1) (o : ℝ) (y : V 1) (T : ℝ) : Prop :=
  0 < T ∧ Φ (o * T) y ∈ range e ∧ ∀ s, 0 < s → s < T → Φ (o * s) y ∉ range e

private theorem First.unique {o T T' : ℝ} {y : V 1} (h : First Φ e o y T) (h' : First Φ e o y T') : T = T' := by
  rcases lt_trichotomy T T' with h1 | h1 | h1
  · exact absurd h.2.1 (h'.2.2 _ h.1 h1)
  · exact h1
  · exact absurd h'.2.1 (h.2.2 _ h'.1 h1)

end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- `exp (2π i x)` -/
private noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

private theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem cis_one : cis 1 = 1 := by simp only [cis, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I

private theorem cis_zero : cis 0 = 1 := by simp [cis]

private theorem cis_eq_one {x : ℝ} : cis x = 1 ↔ ∃ n : ℤ, x = n := by
  simp only [cis]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [h]; push_cast; ring
    have h3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    have := Real.pi_pos
    nlinarith
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem cis_smooth : ContDiff ℝ ∞ cis := by
  unfold cis
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

private theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

private theorem cis_int (n : ℤ) : cis n = 1 := cis_eq_one.2 ⟨n, rfl⟩

private theorem cis_deriv (x : ℝ) : HasDerivAt cis (((2 * Real.pi : ℝ) : ℂ) * Complex.I * cis x) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) (((2 * Real.pi : ℝ) : ℂ) * Complex.I) x := by
    have := (((hasDerivAt_id' x).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
    simpa using this
  exact (h1.cexp).congr_deriv (by rw [cis, mul_comm])

private theorem cis_eq {x y : ℝ} (h : cis x = cis y) : ∃ n : ℤ, y = x + n := by
  have h1 : cis (y - x) = 1 := by
    have : cis (y - x) * cis x = 1 * cis x := by rw [← cis_add, sub_add_cancel, one_mul, h]
    exact mul_right_cancel₀ (cis_ne x) this
  obtain ⟨n, hn⟩ := cis_eq_one.1 h1
  exact ⟨n, by linarith⟩

private theorem cis_surj {w : ℂ} (hw : w ≠ 0) : ∃ x, w = (‖w‖ : ℂ) * cis x := by
  refine ⟨w.arg / (2 * Real.pi), ?_⟩
  have : 2 * Real.pi * (w.arg / (2 * Real.pi)) = w.arg := by field_simp
  rw [cis, this]; exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- local inverse of a map from a three-dimensional space into the level -/
private theorem ob_loc3 {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h3 : Module.finrank ℝ E = 3) {f : E → V 1} (hf : ContDiff ℝ ∞ f) (hl : ∀ x, H (f x) = 1) {a : E}
    (hi : Function.Injective (fderiv ℝ f a)) :
    ∃ π : V 1 → E, (∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ π y) ∧ π (f a) = a ∧ (∀ᶠ y in 𝓝 (f a), H y = 1 → f (π y) = y) ∧ ∀ᶠ x in 𝓝 a, π (f x) = x := by
  let m : ℝ × E → V 1 := fun q => q.1 • f q.2
  have hm : ContDiff ℝ ∞ m := contDiff_fst.smul (hf.comp contDiff_snd)
  have m0 : m (1, a) = f a := one_smul _ _
  have hd : HasFDerivAt m ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (f a) + (fderiv ℝ f a).comp (ContinuousLinearMap.snd ℝ ℝ E)) (1, a) := by
    have h1 : HasFDerivAt (fun q : ℝ × E => f q.2) ((fderiv ℝ f a).comp (ContinuousLinearMap.snd ℝ ℝ E)) (1, a) :=
      HasFDerivAt.comp (1, a) (f := Prod.snd) (g := f) ((hf.differentiable (by simp) a).hasFDerivAt) hasFDerivAt_snd
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1, a) : ℝ × E))).smul h1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [add_comm]
  have hinj : Function.Injective (fderiv ℝ m (1, a)) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨γ, v⟩ h
    have h' : γ • f a + fderiv ℝ f a v = 0 := h
    have h1 := congrArg (fderiv ℝ H (f a)) h'
    rw [map_add, map_smul, star_tangent hH (hf.differentiable (by simp) a).hasFDerivAt hl v, add_zero, map_zero, smul_eq_mul] at h1
    have h3 : γ = 0 := (mul_eq_zero.1 h1).resolve_right (hH.2.2 _ (hl a)).ne'
    subst h3
    rw [zero_smul, zero_add] at h'
    rw [hi (h'.trans (map_zero _).symm)]; rfl
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv' (by rw [finrank_V1, Module.finrank_prod, h3]; simp) hm hinj
  rw [m0] at h3
  have h4 : h.symm (f a) = (1, a) := by have := h.left_inv h1; rwa [h2, m0] at this
  have hc : ContinuousAt h.symm (f a) := h3.self_of_nhds.continuousAt
  refine ⟨fun y => (h.symm y).2, h3.mono fun y hy => contDiffAt_snd.comp _ hy, by simp [h4], ?_, ?_⟩
  · have ht : h.target ∈ 𝓝 (f a) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2, m0] at this)
    have hp : ∀ᶠ y in 𝓝 (f a), 0 < (h.symm y).1 := (continuousAt_fst.comp hc).eventually (lt_mem_nhds (by simp [h4]))
    filter_upwards [ht, hp] with y hy hy2 hy3
    have h5 := h.right_inv hy
    rw [h2] at h5
    have h6 : (h.symm y).1 • f (h.symm y).2 = y := h5
    have h7 : (h.symm y).1 = 1 := star_scale hH hy2 (hl _) (by rw [h6]; exact hy3)
    rwa [h7, one_smul] at h6
  · have hc2 : ContinuousAt (fun x : E => ((1, x) : ℝ × E)) a := by fun_prop
    filter_upwards [hc2.eventually (h.open_source.mem_nhds h1)] with x hx
    have h5 := h.left_inv hx
    rw [h2] at h5
    have h6 : m (1, x) = f x := one_smul _ _
    rw [h6] at h5
    change (h.symm (f x)).2 = x
    rw [h5]

/-- tube coordinates near the binding, together with the phase in them -/
private structure Col (H : V 1 → ℝ) (Q : Set (V 1)) (e : ℂ → V 1) (F : V 1 → ℂ) (Tb : ℝ × ℂ → V 1) (Kh : ℝ × ℝ × ℝ → ℝ) (κ ε : ℝ) : Prop where
  star : IsStrictlyStarShapedLevel H
  κneg : κ < 0
  εpos : 0 < ε
  Tsm : ContDiff ℝ ∞ Tb
  Tlev : ∀ p, H (Tb p) = 1
  Tper : ∀ t w, Tb (t + 1, w) = Tb (t, w)
  Tinj : ∀ t w t' w', ‖w‖ < ε → ‖w'‖ < ε → Tb (t, w) = Tb (t', w') → w = w' ∧ ∃ n : ℤ, t' = t + n
  Tder : ∀ t w, ‖w‖ < ε → Function.Injective (fderiv ℝ Tb (t, w))
  TQ : ∀ y, y ∈ Q ↔ ∃ t, y = Tb (t, 0)
  end1 : ∀ t r, 0 < r → r < ε → e (((r ^ κ : ℝ) : ℂ) * cis t) = Tb (t, (r : ℂ))
  Ksm : ContDiff ℝ ∞ Kh
  Kx : ∀ t x r, Kh (t, x + 1, r) = Kh (t, x, r) + 1
  Kt : ∀ t x r, Kh (t + 1, x, r) = Kh (t, x, r)
  Kb : ∀ t x r, |Kh (t, x, r) - x| ≤ 1
  K0 : ∀ t r, Kh (t, 0, r) = 0
  Kd : ∀ t x r, |r| < ε → 0 < deriv (fun x => Kh (t, x, r)) x
  KF : ∀ t x r, 0 < r → r < ε → F (Tb (t, (r : ℂ) * cis x)) = cis (Kh (t, x, r))

/-- collar coordinates `(θ, t, r)` near the binding, adapted to the phase -/
private structure CC (H : V 1 → ℝ) (Q : Set (V 1)) (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ) : Prop where
  κneg : κ < 0
  εpos : 0 < ε
  sm : ContDiff ℝ ∞ C
  lev : ∀ p, H (C p) = 1
  perθ : ∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)
  pert : ∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)
  zer : ∀ θ t, C (θ, t, 0) = C (0, t, 0)
  Qeq : ∀ y, y ∈ Q ↔ ∃ t, y = C (0, t, 0)
  nQ : ∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ Q
  phase : ∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = cis θ
  end1 : ∀ t r, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * cis t)
  inj : ∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
    r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m
  inj0 : ∀ t t', C (0, t, 0) = C (0, t', 0) → ∃ n : ℤ, t' = t + n
  dinj : ∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))
  dinj0 : ∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))
  nhd : ∀ y ∈ Q, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 → y' ∈ Q ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)

private theorem Col.exists_CC {H : V 1 → ℝ} {Q : Set (V 1)} {e : ℂ → V 1} {F : V 1 → ℂ} {Tb : ℝ × ℂ → V 1} {Kh : ℝ × ℝ × ℝ → ℝ} {κ ε : ℝ}
    (h : Col H Q e F Tb Kh κ ε) : ∃ C ε', CC H Q e F C κ ε' ∧ ∀ t, C (0, t, 0) = Tb (t, 0) := by
  obtain ⟨S₀, hS₀, S1, S2, S3, -⟩ := ob_sat
  have hε := h.εpos
  set ε' := ε / 4 with hε'
  have hε0 : 0 < ε' := by positivity
  let S : ℝ → ℝ := fun r => ε' * S₀ (r / ε')
  have hS : ContDiff ℝ ∞ S := contDiff_const.mul (hS₀.comp (contDiff_id.div_const _))
  have Sid : ∀ r, |r| ≤ ε' → S r = r := fun r hr => by
    simp only [S]; rw [S1 _ (by rw [abs_div, abs_of_pos hε0, div_le_one hε0]; exact hr)]; field_simp
  have Slt : ∀ r, |S r| < ε := fun r => by
    simp only [S]; rw [abs_mul, abs_of_pos hε0]
    have := S3 (r / ε')
    nlinarith
  obtain ⟨g, hg, g1, g2⟩ := ob_fibre_inv (P := ℝ × ℝ) (f := fun q => Kh (q.1.1, q.2, S q.1.2))
    (h.Ksm.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.prodMk (hS.comp (contDiff_snd.comp contDiff_fst)))))
    (fun p u => h.Kd p.1 u (S p.2) (Slt p.2)) (fun p => ⟨1, fun u => h.Kb _ _ _⟩)
  let A : ℝ × ℝ × ℝ → ℝ := fun q => g ((q.2.1, q.2.2), q.1)
  have hA : ContDiff ℝ ∞ A := hg.comp (contDiff_snd.prodMk contDiff_fst)
  have A1 : ∀ θ t r, Kh (t, A (θ, t, r), S r) = θ := fun θ t r => g1 (t, r) θ
  have A2 : ∀ t x r, A (Kh (t, x, S r), t, r) = x := fun t x r => g2 (t, r) x
  have Ath : ∀ θ t r, A (θ + 1, t, r) = A (θ, t, r) + 1 := fun θ t r => by
    rw [← A2 t (A (θ, t, r) + 1) r, h.Kx, A1]
  have Athn : ∀ (m : ℤ) θ t r, A (θ + m, t, r) = A (θ, t, r) + m := fun m θ t r => by
    have hp : Function.Periodic (fun θ => A (θ, t, r) - θ) 1 := fun θ => by simp only [Ath]; ring
    have := hp.int_mul m θ
    simp only [mul_one] at this
    linarith
  have At : ∀ θ t r, A (θ, t + 1, r) = A (θ, t, r) := fun θ t r => by
    rw [← A2 (t + 1) (A (θ, t, r)) r, h.Kt, A1]
  have A0 : ∀ t r, A (0, t, r) = 0 := fun t r => by have := A2 t 0 r; rwa [h.K0] at this
  let w : ℝ × ℝ × ℝ → ℂ := fun q => (S q.2.2 : ℂ) * cis (A q)
  have hw : ContDiff ℝ ∞ w := (Complex.ofRealCLM.contDiff.comp (hS.comp (contDiff_snd.comp contDiff_snd))).mul (cis_smooth.comp hA)
  have wn : ∀ q, ‖w q‖ = |S q.2.2| := fun q => by simp only [w]; rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let C : ℝ × ℝ × ℝ → V 1 := fun q => Tb (q.2.1, w q)
  have hC : ContDiff ℝ ∞ C := h.Tsm.comp ((contDiff_fst.comp contDiff_snd).prodMk hw)
  have w0 : ∀ θ t, w (θ, t, 0) = 0 := fun θ t => by simp only [w]; rw [Sid 0 (by simpa using hε0.le)]; simp
  have wε : ∀ q, ‖w q‖ < ε := fun q => by rw [wn]; exact Slt _
  have wr : ∀ θ t r, 0 < r → r ≤ ε' → w (θ, t, r) = (r : ℂ) * cis (A (θ, t, r)) := fun θ t r h1 h2 => by
    simp only [w]; rw [Sid r (by rw [abs_of_pos h1]; exact h2)]
  have hr4 : ∀ r, r ≤ ε' → r < ε := fun r h => by linarith
  -- derivatives of the plane coordinate
  have wd : ∀ q, ∀ v, fderiv ℝ w q v = ((deriv S q.2.2 * v.2.2 : ℝ) : ℂ) * cis (A q) +
      (S q.2.2 : ℂ) * (((fderiv ℝ A q v : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * cis (A q))) := by
    intro q v
    have l1 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
      simpa using this
    have l2 : HasDerivAt (fun s : ℝ => A (q + s • v)) (fderiv ℝ A q v) 0 := by
      have : HasFDerivAt A (fderiv ℝ A q) (q + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hA.differentiable (by simp) q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) this l1
    have l3 : HasDerivAt (fun s : ℝ => w (q + s • v)) (fderiv ℝ w q v) 0 := by
      have : HasFDerivAt w (fderiv ℝ w q) (q + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hw.differentiable (by simp) q).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) this l1
    have l4 : HasDerivAt (fun s : ℝ => S (q + s • v).2.2) (deriv S q.2.2 * v.2.2) 0 := by
      have a : HasDerivAt S (deriv S q.2.2) (q + (0 : ℝ) • v).2.2 := by
        rw [zero_smul, add_zero]; exact (hS.differentiable (by simp) _).hasDerivAt
      exact HasDerivAt.comp (0 : ℝ) (h₂ := S) (h := fun s : ℝ => (q + s • v).2.2) a (ob_p22 l1)
    have l5 : HasDerivAt (fun s : ℝ => cis (A (q + s • v))) (((fderiv ℝ A q v : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * cis (A q))) 0 := by
      have a := cis_deriv (A (q + (0 : ℝ) • v))
      have := HasDerivAt.scomp (0 : ℝ) (g₁ := cis) (h := fun s : ℝ => A (q + s • v)) a l2
      rw [zero_smul, add_zero] at this
      exact this.congr_deriv (by rw [Complex.real_smul])
    have l6 := (l4.ofReal_comp).mul l5
    rw [zero_smul, add_zero] at l6
    exact l3.unique l6
  have Cd : ∀ q v, fderiv ℝ C q v = fderiv ℝ Tb (q.2.1, w q) (v.2.1, fderiv ℝ w q v) := fun q v => by
    have a := HasFDerivAt.comp q (f := fun q : ℝ × ℝ × ℝ => (q.2.1, w q)) (g := Tb) (h.Tsm.differentiable (by simp) (q.2.1, w q)).hasFDerivAt
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).prodMk (hw.differentiable (by simp) q).hasFDerivAt)
    have a' : HasFDerivAt C _ q := a
    rw [a'.fderiv]; rfl
  have Sd : ∀ r, |r| ≤ ε' → deriv S r = 1 := fun r hr => by
    have h1 : HasDerivWithinAt S (deriv S r) (Icc (-ε') ε') r := (hS.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt S 1 (Icc (-ε') ε') r := (hasDerivWithinAt_id r _).congr (fun x hx => Sid x (abs_le.2 hx)) (Sid r hr)
    exact (uniqueDiffOn_Icc (by linarith) r (abs_le.1 hr)).eq_deriv _ h1 h2
  -- vanishing derivative of the plane coordinate
  have w00 : ∀ q : ℝ × ℝ × ℝ, |q.2.2| ≤ ε' → ∀ v, fderiv ℝ w q v = 0 → v.2.2 = 0 ∧ (q.2.2 ≠ 0 → fderiv ℝ A q v = 0) := by
    intro q hq v hv
    rw [wd, Sd _ hq, Sid _ hq, one_mul] at hv
    have h1 : (((v.2.2 : ℝ) : ℂ) + ((q.2.2 * fderiv ℝ A q v * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * cis (A q) = 0 := by
      rw [← hv]; push_cast; ring
    have h2 := (mul_eq_zero.1 h1).resolve_right (cis_ne _)
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero,
      add_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.zero_im] at h3 h4
    refine ⟨h3, fun h0 => ?_⟩
    have := Real.pi_pos
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact (mul_eq_zero.1 h5).resolve_left h0
    · linarith
  refine ⟨C, ε', ?_, fun t => by simp only [C, w0]⟩
  refine ⟨h.κneg, hε0, hC, fun p => h.Tlev _, fun θ t r => ?_, fun θ t r => ?_, fun θ t => ?_, fun y => ?_, fun θ t r h1 h2 h3 => ?_,
    fun θ t r h1 h2 => ?_, fun t r h1 h2 => ?_, fun θ t r θ' t' r' h1 h2 h3 h4 h5 => ?_, fun t t' h1 => ?_, fun θ t r h1 h2 => ?_,
    fun θ t r h1 => ?_, fun y hy ρ hρ => ?_⟩
  · simp only [C, w, Ath, cis_add, cis_one, mul_one]
  · simp only [C, w, At, h.Tper]
  · simp only [C, w0]
  · rw [h.TQ]; simp only [C, w0]
  · obtain ⟨t', ht'⟩ := (h.TQ _).1 h3
    have := (h.Tinj _ _ _ _ (wε _) (by simpa using hε) ht').1
    have h4 := wn (θ, t, r)
    rw [this, norm_zero, Sid r (by rw [abs_of_pos h1]; exact h2), abs_of_pos h1] at h4
    linarith
  · simp only [C]
    rw [wr _ _ _ h1 h2, h.KF _ _ _ h1 (hr4 _ h2)]
    have := A1 θ t r
    rw [Sid r (by rw [abs_of_pos h1]; exact h2)] at this
    rw [this]
  · simp only [C]
    rw [wr _ _ _ h1 h2, A0, cis_zero, mul_one, h.end1 _ _ h1 (hr4 _ h2)]
  · obtain ⟨a1, n, a2⟩ := h.Tinj _ _ _ _ (wε _) (wε _) h5
    change t' = t + n at a2
    have a3 : r = r' := by
      have b1 := wn (θ, t, r); have b2 := wn (θ', t', r')
      rw [a1] at b1
      rw [Sid r (by rw [abs_of_pos h1]; exact h2), abs_of_pos h1] at b1
      rw [Sid r' (by rw [abs_of_pos h3]; exact h4), abs_of_pos h3] at b2
      exact b1.symm.trans b2
    refine ⟨a3, ⟨n, a2⟩, ?_⟩
    subst a3
    rw [wr _ _ _ h1 h2, wr _ _ _ h1 h2] at a1
    have a4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h1.ne') a1
    obtain ⟨m, hm⟩ := cis_eq a4
    have hp : Function.Periodic (fun t => A (θ', t, r)) 1 := fun t => At _ _ _
    have a5 := hp.int_mul n t
    simp only [mul_one] at a5
    rw [a2, a5, ← Athn] at hm
    refine ⟨m, ?_⟩
    rw [← A1 θ' t r, hm, A1]
  · simp only [C, w0] at h1
    exact (h.Tinj _ _ _ _ (by simpa using hε) (by simpa using hε) h1).2
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [Cd] at hv
    have a1 := h.Tder _ _ (wε (θ, t, r)) (hv.trans (map_zero _).symm)
    obtain ⟨a2, a3⟩ := Prod.mk_eq_zero.1 a1
    obtain ⟨a4, a5⟩ := w00 (θ, t, r) (by change |r| ≤ ε'; rw [abs_of_pos h1]; exact h2) v a3
    have a6 := a5 h1.ne'
    -- the phase recovers `θ`
    have a7 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Kh (q.2.1, A q, S q.2.2)) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (θ, t, r) := by
      have : (fun q : ℝ × ℝ × ℝ => Kh (q.2.1, A q, S q.2.2)) = Prod.fst := funext fun q => A1 q.1 q.2.1 q.2.2
      rw [this]; exact hasFDerivAt_fst
    have a8 := HasFDerivAt.comp (θ, t, r) (g := Kh) (f := fun q : ℝ × ℝ × ℝ => (q.2.1, A q, S q.2.2)) (h.Ksm.differentiable (by simp) _).hasFDerivAt
      ((((hasFDerivAt_fst (𝕜 := ℝ)).comp (θ, t, r) (hasFDerivAt_snd (𝕜 := ℝ)))).prodMk ((hA.differentiable (by simp) _).hasFDerivAt.prodMk
        ((hS.differentiable (by simp) _).hasFDerivAt.comp (θ, t, r) ((hasFDerivAt_snd (𝕜 := ℝ)).comp (θ, t, r) (hasFDerivAt_snd (𝕜 := ℝ))))))
    have a9 := DFunLike.congr_fun (a7.unique a8) v
    have a10 : v.1 = fderiv ℝ Kh (t, A (θ, t, r), S r) (v.2.1, fderiv ℝ A (θ, t, r) v, fderiv ℝ S r v.2.2) := a9
    rw [a2, a6, a4, map_zero] at a10
    have a11 : v.1 = 0 := a10.trans (map_zero _)
    exact Prod.ext a11 (Prod.ext a2 a4)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have a0 : HasFDerivAt (fun q : ℝ × ℝ => C (θ, q.1, q.2)) _ (t, r) := HasFDerivAt.comp (t, r) (g := C) (f := fun q : ℝ × ℝ => (θ, q))
      (hC.differentiable (by simp) _).hasFDerivAt ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    rw [a0.fderiv] at hv
    have hv' : fderiv ℝ C (θ, t, r) (0, v) = 0 := hv
    rw [Cd] at hv'
    have a1 := h.Tder _ _ (wε (θ, t, r)) (hv'.trans (map_zero _).symm)
    obtain ⟨a2, a3⟩ := Prod.mk_eq_zero.1 a1
    exact Prod.ext a2 (w00 (θ, t, r) h1 _ a3).1
  · obtain ⟨t, rfl⟩ := (h.TQ y).1 hy
    obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 h.star (by simp [Complex.finrank_real_complex]) h.Tsm h.Tlev (h.Tder t 0 (by simpa using hε))
    have hsmall : ∀ᶠ y in 𝓝 (Tb (t, 0)), ‖(π y).2‖ < min ρ ε' := by
      have hc : ContinuousAt (fun y => ‖(π y).2‖) (Tb (t, 0)) := (continuousAt_snd.comp hπ.self_of_nhds.continuousAt).norm
      exact hc.eventually (gt_mem_nhds (by simp [π0]; exact ⟨hρ, hε0⟩))
    filter_upwards [π1, hsmall] with y h1 h2 hyS
    have h3 := h1 hyS
    by_cases h0 : (π y).2 = 0
    · left; exact (h.TQ y).2 ⟨(π y).1, by rw [← h0]; exact h3.symm⟩
    · right
      have hn := norm_pos_iff.2 h0
      obtain ⟨x, hx⟩ := cis_surj h0
      have h4 : ‖(π y).2‖ ≤ ε' := h2.le.trans (min_le_right _ _)
      refine ⟨Kh ((π y).1, x, S ‖(π y).2‖), (π y).1, ‖(π y).2‖, hn, h2.trans_le (min_le_left _ _), ?_⟩
      simp only [C]
      rw [wr _ _ _ hn h4, A2, ← hx]
      exact h3.symm

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal Manifold
/-- a function with integer values near a point and a limit is locally constant -/
private theorem cis_loc {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ} (h : Tendsto f l (𝓝 c)) (h1 : ∀ᶠ x in l, cis (f x) = 1) (hc : cis c = 1) :
    ∀ᶠ x in l, f x = c := by
  obtain ⟨n, hn⟩ := cis_eq_one.1 hc
  filter_upwards [h1, h.eventually (Metric.ball_mem_nhds c one_pos)] with x h2 h3
  obtain ⟨m, hm⟩ := cis_eq_one.1 h2
  have h3 : |f x - c| < 1 := h3
  rw [hm, hn] at h3
  have : |m - n| < 1 := by exact_mod_cast h3
  rw [Int.abs_lt_one_iff, sub_eq_zero] at this
  exact hm.trans ((by exact_mod_cast this : (m : ℝ) = n).trans hn.symm)

variable {H : V 1 → ℝ} {F : V 1 → ℂ}
variable {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ}
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem ob_curve {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p v : E}
    (hf : DifferentiableAt ℝ f p) {γ : ℝ → E} {a : ℝ} (hγ : HasDerivAt γ v a) (h0 : γ a = p) : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f p v) a := by
  subst h0; exact HasFDerivAt.comp_hasDerivAt a hf.hasFDerivAt hγ

/-- uniformity along a periodic zero section -/
private theorem ob_unif {U : Set (ℝ × ℂ)} (hU : IsOpen U) (h0 : ∀ t, (t, (0 : ℂ)) ∈ U) (hp : ∀ t w, (t + 1, w) ∈ U ↔ (t, w) ∈ U) :
    ∃ c > 0, ∀ t w, ‖w‖ < c → (t, w) ∈ U := by
  obtain ⟨A, B, hA, hB, hA1, hB1, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℂ))) hU
    (by rintro ⟨t, w⟩ ⟨-, hw⟩; have hw' : w = 0 := hw
        subst hw'; exact h0 t)
  obtain ⟨c, hc, h1⟩ := Metric.isOpen_iff.1 hB 0 (hB1 rfl)
  refine ⟨c, hc, fun t w hw => ?_⟩
  have h2 : (Int.fract t, w) ∈ U := hAB ⟨hA1 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, h1 (mem_ball_zero_iff.2 hw)⟩
  have h3 : ∀ s, ((s + 1, w) ∈ U) = ((s, w) ∈ U) := fun s => propext (hp s w)
  have h4 : Function.Periodic (fun s => (s, w) ∈ U) 1 := h3
  have := h4.int_mul ⌊t⌋ (Int.fract t)
  simp only [mul_one, Int.fract_add_floor] at this
  exact this.symm ▸ h2

/-- a frame of the contact planes along `P` -/
private structure Fr {H : V 1 → ℝ} (P : ReebOrbit H) (a b : ℝ → V 1) : Prop where
  sa : ContDiff ℝ ∞ a
  sb : ContDiff ℝ ∞ b
  pa : ∀ t, a (t + 1) = a t
  pb : ∀ t, b (t + 1) = b t
  xa : ∀ t, IsInXi H (P.x (P.T * t)) (a t)
  xb : ∀ t, IsInXi H (P.x (P.T * t)) (b t)
  pos : ∀ t, 0 < omega0 (a t) (b t)

/-- the vector with coordinate `w` -/
private def Nt (a b : ℝ → V 1) (t : ℝ) (w : ℂ) : V 1 := w.re • a t + w.im • b t

private theorem Nt_add (a b : ℝ → V 1) (t : ℝ) (w w' : ℂ) : Nt a b t (w + w') = Nt a b t w + Nt a b t w' := by
  simp only [Nt, Complex.add_re, Complex.add_im, add_smul]; abel

private theorem Nt_smul (a b : ℝ → V 1) (t r : ℝ) (w : ℂ) : Nt a b t (r • w) = r • Nt a b t w := by
  simp only [Nt, Complex.smul_re, Complex.smul_im, smul_add, smul_smul, smul_eq_mul]

private theorem Nt_zero (a b : ℝ → V 1) (t : ℝ) : Nt a b t 0 = 0 := by simp [Nt]

variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1}
private theorem Nt_xi (h : Fr P a b) (t : ℝ) (w : ℂ) : IsInXi H (P.x (P.T * t)) (Nt a b t w) := by
  constructor
  · rw [← ka_liouvilleCLM_apply, Nt, map_add, map_smul, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, (h.xa t).1, (h.xb t).1]; simp
  · rw [Nt, map_add, map_smul, map_smul, (h.xa t).2, (h.xb t).2]; simp

private theorem Nt_inj (h : Fr P a b) (t : ℝ) {w : ℂ} (hw : Nt a b t w = 0) : w = 0 := by
  have h1 := congrArg (omega0 (a t)) hw
  have h2 := congrArg (omega0 (b t)) hw
  have h3 : ∀ v : V 1, omega0 v 0 = 0 := fun v => by have := ka_om_smul_right (0 : ℝ) (0 : V 1) v; simpa using this
  rw [h3, Nt, ka_om_add_right, ka_om_smul_right, ka_om_smul_right, ka_om_self, mul_zero, zero_add] at h1
  rw [h3, Nt, ka_om_add_right, ka_om_smul_right, ka_om_smul_right, ka_om_self, mul_zero, add_zero, ka_om_anti] at h2
  have := h.pos t
  apply Complex.ext
  · rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · linarith
  · exact (mul_eq_zero.1 h1).resolve_right this.ne'

private theorem Nt_inj' (h : Fr P a b) (t : ℝ) {w w' : ℂ} (hw : Nt a b t w = Nt a b t w') : w = w' := by
  have h1 : Nt a b t (w - w') = 0 := by
    have := Nt_add a b t (w - w') w'
    rw [sub_add_cancel, hw] at this
    exact (right_eq_add.1 this)
  exact sub_eq_zero.1 (Nt_inj h t h1)

private theorem Nt_smooth (h : Fr P a b) : ContDiff ℝ ∞ fun q : ℝ × ℂ => Nt a b q.1 q.2 :=
  ((Complex.reCLM.contDiff.comp contDiff_snd).smul (h.sa.comp contDiff_fst)).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul (h.sb.comp contDiff_fst))

/-- a tube around `P` -/
private structure Tube (P : ReebOrbit H) (a b : ℝ → V 1) (Tb : ℝ × ℂ → V 1) (c : ℝ) : Prop where
  cpos : 0 < c
  sm : ContDiff ℝ ∞ Tb
  lev : ∀ q, H (Tb q) = 1
  per : ∀ t w, Tb (t + 1, w) = Tb (t, w)
  eq : ∀ t w, ‖w‖ < c → Tb (t, w) = proj H (P.x (P.T * t) + Nt a b t w)
  zer : ∀ t, Tb (t, 0) = P.x (P.T * t)
  inj : ∀ t w t' w', ‖w‖ < c → ‖w'‖ < c → Tb (t, w) = Tb (t', w') → w = w' ∧ ∃ n : ℤ, t' = t + n
  dinj : ∀ t w, ‖w‖ < c → Function.Injective (fderiv ℝ Tb (t, w))
  D0 : ∀ t r w, fderiv ℝ Tb (t, 0) (r, w) = (r * P.T) • reeb H (P.x (P.T * t)) + Nt a b t w
  nhd : ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 → ∃ t w, ‖w‖ < ρ ∧ y' = Tb (t, w)

private theorem exists_tube (hH : IsStrictlyStarShapedLevel H) (hP : P.IsPrime) (h : Fr P a b) : ∃ Tb c, Tube P a b Tb c := by
  obtain ⟨Tb, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_adapted_tube H hH P hP a b h.sa h.sb h.pa h.pb h.xa h.xb h.pos
  exact ⟨Tb, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1} {Tb : ℝ × ℂ → V 1} {c : ℝ}
private theorem ob_range (hH : IsStrictlyStarShapedLevel H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → V 1} (hf : Differentiable ℝ f)
    {π : V 1 → E} {y v : V 1} (hy : H y = 1) (hv : fderiv ℝ H y v = 0) (hπ : DifferentiableAt ℝ π y) (h : ∀ᶠ y' in 𝓝 y, H y' = 1 → f (π y') = y') :
    fderiv ℝ f (π y) (fderiv ℝ π y v) = v := by
  let γ : ℝ → V 1 := fun s => proj H (y + s • v)
  have hne := star_ne hH hy
  have hγ0 : γ 0 = y := by simp only [γ, zero_smul, add_zero]; exact tnb_proj_self H hH hy
  have hγ : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have := ob_curve ((contDiffAt_aCoord_proj H hH y hne).2.differentiableAt (by simp)) h1 (by simp)
    rwa [tnb_proj_fderiv H hH hy hv] at this
  have hl : ∀ᶠ s in 𝓝 (0 : ℝ), H (γ s) = 1 := by
    have hc : ContinuousAt (fun s : ℝ => y + s • v) 0 := by fun_prop
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds (by simpa using hne : y + (0 : ℝ) • v ≠ 0))] with s hs
    exact proj_mem_energySurface H hH _ hs
  have h1 := ob_curve hπ hγ hγ0
  have h2 := ob_curve (hf (π y)) h1 (by rw [hγ0])
  have h5 : Tendsto γ (𝓝 0) (𝓝 y) := by have := hγ.continuousAt.tendsto; rwa [hγ0] at this
  refine h2.unique (hγ.congr_of_eventuallyEq ?_)
  filter_upwards [hl, h5.eventually h] with s a1 a2 using a2 a1

/-- the Reeb field in tube coordinates -/
private theorem Tube.field (h : Tube P a b Tb c) (hH : IsStrictlyStarShapedLevel H) : ∃ A : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ A ∧
    (∀ t w, ‖w‖ < c / 2 → fderiv ℝ Tb (t, w) (A (t, w)) = reeb H (Tb (t, w))) ∧ (∀ t w, A (t + 1, w) = A (t, w)) ∧ ∀ t, A (t, 0) = (1 / P.T, 0) := by
  classical
  have hc := h.cpos
  let A₀ : ℝ × ℂ → ℝ × ℂ := fun q => if h : ∃ v, fderiv ℝ Tb q v = reeb H (Tb q) then h.choose else 0
  have hA₀ : ∀ q v, ‖q.2‖ < c → fderiv ℝ Tb q v = reeb H (Tb q) → A₀ q = v := by
    intro q v hq hv
    have h1 : ∃ v, fderiv ℝ Tb q v = reeb H (Tb q) := ⟨v, hv⟩
    have h2 : A₀ q = h1.choose := dif_pos h1
    rw [h2]; exact h.dinj q.1 q.2 hq (h1.choose_spec.trans hv.symm)
  have hloc : ∀ q : ℝ × ℂ, ‖q.2‖ < c → ContDiffAt ℝ ∞ A₀ q ∧ fderiv ℝ Tb q (A₀ q) = reeb H (Tb q) := by
    intro q hq
    obtain ⟨π, hπ, π0, π1, π2⟩ := ob_loc3 hH (by simp) h.sm h.lev (h.dinj q.1 q.2 hq)
    have hT : ContinuousAt Tb q := h.sm.continuous.continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, fderiv ℝ Tb q' (fderiv ℝ π (Tb q') (reeb H (Tb q'))) = reeb H (Tb q') := by
      filter_upwards [hT.eventually hπ, hT.eventually π1.eventually_nhds, π2] with q' a1 a2 a3
      have := ob_range hH (h.sm.differentiable (by simp)) (h.lev q') (ka_reeb_spec H hH _ (h.lev q')).2.2.1 (a1.differentiableAt (by simp)) a2
      rwa [a3] at this
    have hq' : ∀ᶠ q' : ℝ × ℂ in 𝓝 q, ‖q'.2‖ < c := (continuous_snd.norm.continuousAt (x := q)).eventually (gt_mem_nhds hq)
    refine ⟨?_, by rw [hA₀ q _ hq hev.self_of_nhds]; exact hev.self_of_nhds⟩
    have hR := ka_reeb_contDiffAt H hH _ (h.lev q)
    have h1 : ContDiffAt ℝ ∞ (fun q' => fderiv ℝ π (Tb q') (reeb H (Tb q'))) q :=
      (((hπ.self_of_nhds.fderiv_right (m := ∞) (by simp)).comp q h.sm.contDiffAt).clm_apply (hR.comp q h.sm.contDiffAt))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev, hq'] with q' a1 a2 using hA₀ q' _ a2 a1
  have Dper : ∀ t w, fderiv ℝ Tb (t + 1, w) = fderiv ℝ Tb (t, w) := fun t w => by
    have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := Tb) (x := (t, w)) ((1 : ℝ), (0 : ℂ))
    have h6 : (fun q : ℝ × ℂ => Tb (q + ((1 : ℝ), (0 : ℂ)))) = Tb := funext fun q => by
      obtain ⟨t, w⟩ := q; simp only [Prod.mk_add_mk, add_zero]; exact h.per t w
    rw [h6] at h5
    simp only [Prod.mk_add_mk, add_zero] at h5
    exact h5.symm
  let β : ContDiffBump (0 : ℂ) := ⟨c / 2, 3 * c / 4, by positivity, by linarith⟩
  have β1 : ∀ w : ℂ, ‖w‖ ≤ c / 2 → β w = 1 := fun w hw => β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
  refine ⟨fun q => β q.2 • A₀ q, ?_, fun t w hw => ?_, fun t w => ?_, fun t => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    rcases lt_or_ge ‖q.2‖ c with hq | hq
    · exact (β.contDiff.contDiffAt.comp q contDiffAt_snd).smul (hloc q hq).1
    · refine (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.norm.continuousAt (x := q)).eventually (lt_mem_nhds (by linarith : 3 * c / 4 < ‖q.2‖))] with q' hq'
      rw [β.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hq'), zero_smul]
  · change fderiv ℝ Tb (t, w) (β w • A₀ (t, w)) = _
    rw [β1 w hw.le, one_smul]; exact (hloc (t, w) (by change ‖w‖ < c; linarith)).2
  · change β w • A₀ (t + 1, w) = β w • A₀ (t, w)
    rcases lt_or_ge ‖w‖ c with hw | hw
    · congr 1
      refine hA₀ _ _ hw ?_
      rw [Dper, h.per]; exact (hloc (t, w) hw).2
    · rw [β.zero_of_le_dist (by rw [dist_zero_right]; change 3 * c / 4 ≤ ‖w‖; linarith), zero_smul, zero_smul]
  · change β 0 • A₀ (t, 0) = _
    rw [β1 0 (by rw [norm_zero]; positivity), one_smul]
    refine hA₀ _ _ (by change ‖(0 : ℂ)‖ < c; rw [norm_zero]; exact hc) ?_
    rw [h.D0, h.zer, Nt_zero, add_zero, one_div, inv_mul_cancel₀ P.T_pos.ne', one_smul]

/-- derivative of the Reeb field in tube coordinates -/
private theorem Tube.lin (h : Tube P a b Tb c) (hH : IsStrictlyStarShapedLevel H) (hf : Fr P a b) {A : ℝ × ℂ → ℝ × ℂ} (hA : ContDiff ℝ ∞ A)
    (A1 : ∀ t w, ‖w‖ < c / 2 → fderiv ℝ Tb (t, w) (A (t, w)) = reeb H (Tb (t, w))) (A0 : ∀ t, A (t, 0) = (1 / P.T, 0)) (t : ℝ) (u : ℂ) :
    (1 / P.T) • deriv (fun s => Nt a b s u) t + (((fderiv ℝ A (t, 0) (0, u)).1 * P.T) • reeb H (P.x (P.T * t)) + Nt a b t (fderiv ℝ A (t, 0) (0, u)).2) =
      fderiv ℝ (reeb H) (P.x (P.T * t)) (Nt a b t u) := by
  have hc := h.cpos
  have hD : ContDiff ℝ ∞ (fderiv ℝ Tb) := h.sm.fderiv_right (by simp)
  have g1 : HasDerivAt (fun s : ℝ => ((t, s • u) : ℝ × ℂ)) (0, u) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u)
  have g0 : ((t, (0 : ℝ) • u) : ℝ × ℂ) = (t, 0) := by simp
  have d1 := ob_curve (hD.differentiable (by simp) (t, 0)) g1 g0
  have d2 := ob_curve (hA.differentiable (by simp) (t, 0)) g1 g0
  have d3 := d1.clm_apply d2
  have hR : DifferentiableAt ℝ (reeb H) (Tb (t, 0)) := (ka_reeb_contDiffAt H hH _ (h.lev _)).differentiableAt (by simp)
  have d4 := ob_curve hR (ob_curve (h.sm.differentiable (by simp) (t, 0)) g1 g0) (by simp)
  have he : (fun s : ℝ => fderiv ℝ Tb (t, s • u) (A (t, s • u))) =ᶠ[𝓝 0] fun s : ℝ => reeb H (Tb (t, s • u)) := by
    have hcc : ContinuousAt (fun s : ℝ => ‖s • u‖) 0 := by fun_prop
    filter_upwards [hcc.eventually (gt_mem_nhds (by simp; positivity : ‖(0 : ℝ) • u‖ < c / 2))] with s hs using A1 _ _ hs
  have d5 := d3.unique (d4.congr_of_eventuallyEq he)
  rw [zero_smul, A0, h.D0 t 0 u, h.zer, zero_mul, zero_smul, zero_add] at d5
  -- symmetry of the second derivative
  have hsym : fderiv ℝ (fderiv ℝ Tb) (t, 0) (0, u) (1 / P.T, 0) = fderiv ℝ (fderiv ℝ Tb) (t, 0) (1 / P.T, 0) (0, u) :=
    ((h.sm.contDiffAt (x := (t, (0 : ℂ)))).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) _ _
  have e1 : fderiv ℝ (fderiv ℝ Tb) (t, 0) (1 / P.T, 0) (0, u) = (1 / P.T) • deriv (fun s => Nt a b s u) t := by
    have f1 := ob_curve (hD.differentiable (by simp) (t, 0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℂ))) rfl
    have f2 := f1.clm_apply (hasDerivAt_const t ((0 : ℝ), u))
    simp only [h.D0, zero_mul, zero_smul, zero_add, map_zero, add_zero] at f2
    have : (((1 / P.T, 0) : ℝ × ℂ)) = (1 / P.T) • ((1 : ℝ), (0 : ℂ)) := by simp
    rw [this, map_smul, ContinuousLinearMap.smul_apply, f2.deriv]
    simp [Nt_zero]
  have e2 := h.D0 t (fderiv ℝ A (t, 0) (0, u)).1 (fderiv ℝ A (t, 0) (0, u)).2
  rw [Prod.mk.eta] at e2
  rw [hsym, e1, e2] at d5
  exact d5

private theorem ob_lin {S : ℝ → CauchyRiemannIndex.Mat 1} (hS : Continuous S) (t : ℝ) (ζ₀ : CauchyRiemannIndex.Vec 1) :
    ∃ ζ : ℝ → CauchyRiemannIndex.Vec 1, ζ t = ζ₀ ∧ ∀ s, HasDerivAt ζ (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * S s) (ζ s)) s := by
  obtain ⟨x, ⟨h0, hx⟩, -⟩ := AsymptoticOperator.linearODE_existsUnique
    (fun s => (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)) (CauchyRiemannIndex.J₀ 1 * S (s + t)))
    ((LinearMap.continuous_of_finiteDimensional ((Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)).comp
      (continuous_const.mul (hS.comp (continuous_id.add continuous_const)))) ζ₀
  refine ⟨fun s => x (s - t), by simp only [sub_self]; exact h0, fun s => ?_⟩
  have := (hx (s - t)).comp_sub_const s t
  rw [sub_add_cancel] at this
  exact this

/-- Along `P`, `T DR n - n'` is tangent to the contact planes for a field `n` of vectors in them. -/
private theorem ob_xi_deriv (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {n : ℝ → V 1} {n' : V 1} {t : ℝ}
    (hn : ∀ t, IsInXi H (P.x (P.T * t)) (n t)) (hd : HasDerivAt n n' t) :
    IsInXi H (P.x (P.T * t)) (P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (n t) - n') := by
  obtain ⟨Z, hZ, -⟩ := exists_unitaryXiFrame_hasXiLoopWind_iff H hH J hJ P
  obtain ⟨S, hS, -, hA, -⟩ := (asympOp_frame_bridge H hH J hJ P).2 Z hZ
  obtain ⟨ζ₀, hζ₀⟩ := (hZ.2.2 t).2.1 _ (hn t)
  obtain ⟨ζ, h0, hζ⟩ := ob_lin hS.1 t ζ₀
  have h1 := hasDerivAt_unitaryFrame_apply_of_linearized H hH J P Z hZ S hS hA ζ (fun t => hζ t) (P.T * t)
  have h2 : HasDerivAt (fun s => Z s (ζ s)) (P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (n t)) t := by
    have := h1.scomp t (h := fun s => P.T * s) (by simpa using (hasDerivAt_id' t).const_mul P.T)
    have e : ∀ s, P.T * s / P.T = s := fun s => by field_simp [P.T_pos.ne']
    rw [e, h0, hζ₀] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp, e]
  have h3 := h2.sub hd
  have hx : HasDerivAt (fun s => P.x (P.T * s)) (P.T • reeb H (P.x (P.T * t))) t :=
    (P.hasDerivAt (P.T * t)).scomp t (by simpa using (hasDerivAt_id' t).const_mul P.T)
  have key : ∀ {Λ : V 1 → V 1 →L[ℝ] ℝ}, ContDiff ℝ ∞ Λ → (∀ s, Λ (P.x (P.T * s)) (Z s (ζ s) - n s) = 0) →
      Λ (P.x (P.T * t)) (P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (n t) - n') = 0 := by
    intro Λ hΛ h0'
    have h4 := (ob_curve (hΛ.differentiable (by simp) _) hx rfl).clm_apply h3
    have h5 : (fun s => Λ (P.x (P.T * s)) ((fun s => Z s (ζ s)) s - n s)) = fun _ => 0 := funext h0'
    have h6 : HasDerivAt (fun s => Λ (P.x (P.T * s)) ((fun s => Z s (ζ s)) s - n s)) _ t := h4
    rw [h5] at h6
    have h7 := h6.unique (hasDerivAt_const t (0 : ℝ))
    simp only [Pi.sub_apply, h0, hζ₀, sub_self, map_zero, zero_add] at h7
    exact h7
  constructor
  · rw [← ka_liouvilleCLM_apply]
    refine key ka_liouvilleCLM_contDiff fun s => ?_
    rw [map_sub, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, ((hZ.2.2 s).1 _).1, (hn s).1, sub_zero]
  · refine key (hH.1.fderiv_right (by simp)) fun s => ?_
    rw [map_sub, ((hZ.2.2 s).1 _).2, (hn s).2, sub_zero]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
private theorem cis_neg (x : ℝ) : cis (-x) * cis x = 1 := by rw [← cis_add, neg_add_cancel, cis_zero]

/-- A planar field vanishing at `0`, in polar coordinates. -/
private theorem ob_blow {A : ℝ × ℂ → ℝ × ℂ} (hA : ContDiff ℝ ∞ A) (hp : ∀ t w, A (t + 1, w) = A (t, w)) {k : ℝ} (h0 : ∀ t, A (t, 0) = (k, 0)) :
    ∃ X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ X ∧ Per2 X ∧
      (∀ t x, X (t, x, 0) = (k, ((fderiv ℝ A (t, 0) (0, cis x)).2 * cis (-x)).im / (2 * Real.pi), 0)) ∧
      ∀ (γ : ℝ → ℝ × ℝ × ℝ) (s : ℝ), HasDerivAt γ (X (γ s)) s →
        HasDerivAt (fun s => (((γ s).1, ((γ s).2.2 : ℂ) * cis (γ s).2.1) : ℝ × ℂ)) (A ((γ s).1, ((γ s).2.2 : ℂ) * cis (γ s).2.1)) s := by
  obtain ⟨M1, M2⟩ := hadamard_integral_fderiv (fun q : ℝ × ℂ => (A q).2) (contDiff_snd.comp hA)
  set M : ℝ × ℂ → ℂ →L[ℝ] ℂ := fun p => ∫ θ in (0 : ℝ)..1, fderiv ℝ (fun a => (A (p.1, a)).2) (θ • p.2) with hM
  have M3 : ∀ t w, (A (t, w)).2 = M (t, w) w := fun t w => by
    have := M2 (t, w); simp only [h0, zero_add] at this; exact this
  have Mp : ∀ t w, M (t + 1, w) = M (t, w) := fun t w => by simp only [hM, hp]
  have M0 : ∀ t u, M (t, 0) u = (fderiv ℝ A (t, 0) (0, u)).2 := fun t u => by
    have h1 : M (t, 0) = fderiv ℝ (fun a => (A (t, a)).2) 0 := by simp [hM]
    have h2 : HasFDerivAt (fun a : ℂ => A (t, a)) ((fderiv ℝ A (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) (f := fun a : ℂ => ((t, a) : ℝ × ℂ)) (hA.differentiable (by simp) (t, 0)).hasFDerivAt
        ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)))
    have h3 : HasFDerivAt (fun a : ℂ => (A (t, a)).2) ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ A (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) 0 :=
      HasFDerivAt.comp (0 : ℂ) (g := Prod.snd) hasFDerivAt_snd h2
    rw [h1, h3.fderiv]; rfl
  let pw : ℝ × ℝ × ℝ → ℝ × ℂ := fun p => (p.1, (p.2.2 : ℂ) * cis p.2.1)
  have hcx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => cis p.2.1 := cis_smooth.comp (contDiff_fst.comp contDiff_snd)
  have hpw : ContDiff ℝ ∞ pw := contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul hcx)
  let m : ℝ × ℝ × ℝ → ℂ := fun p => M (pw p) (cis p.2.1) * cis (-p.2.1)
  have hm : ContDiff ℝ ∞ m := ((M1.comp hpw).clm_apply hcx).mul (cis_smooth.comp (contDiff_fst.comp contDiff_snd).neg)
  let X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => ((A (pw p)).1, (m p).im / (2 * Real.pi), p.2.2 * (m p).re)
  have c1 : ∀ x, cis (x + 1) = cis x := fun x => by rw [cis_add, cis_one, mul_one]
  have c2 : ∀ x, cis (-(x + 1)) = cis (-x) := fun x => by rw [← c1 (-(x + 1))]; congr 1; ring
  refine ⟨X, ?_, ⟨fun t x r => ?_, fun t x r => ?_⟩, fun t x => ?_, fun γ s hγ => ?_⟩
  · exact (contDiff_fst.comp (hA.comp hpw)).prodMk (((Complex.imCLM.contDiff.comp hm).div_const _).prodMk
      ((contDiff_snd.comp contDiff_snd).mul (Complex.reCLM.contDiff.comp hm)))
  · simp only [X, m, pw, hp, Mp]
  · simp only [X, m, pw, c1, c2]
  · simp only [X, m, pw, Complex.ofReal_zero, zero_mul, h0, M0]
  · have g1 : HasDerivAt (fun s => (γ s).1) (X (γ s)).1 s := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := γ s)).comp_hasDerivAt s hγ
      exact this
    have g2 : HasDerivAt (fun s => (γ s).2.1) (X (γ s)).2.1 s := ob_p21 hγ
    have g3 : HasDerivAt (fun s => (γ s).2.2) (X (γ s)).2.2 s := ob_p22 hγ
    have g4 : HasDerivAt (fun s => ((γ s).2.2 : ℂ) * cis (γ s).2.1) _ s := (g3.ofReal_comp).mul (HasDerivAt.scomp s (h := fun s => (γ s).2.1) (cis_deriv _) g2)
    refine (g1.prodMk g4).congr_deriv (Prod.ext rfl ?_)
    change _ = (A (pw (γ s))).2
    set p := γ s
    have h1 : (A (pw p)).2 = (p.2.2 : ℂ) * M (pw p) (cis p.2.1) := by
      have : (A (pw p)).2 = M (pw p) ((p.2.2 : ℂ) * cis p.2.1) := M3 _ _
      rw [this, ← Complex.real_smul, map_smul, Complex.real_smul]
    have h2 : M (pw p) (cis p.2.1) = m p * cis p.2.1 := by simp only [m]; rw [mul_assoc, cis_neg, mul_one]
    rw [h1, h2]
    simp only [X, Complex.real_smul]
    have h3 : ((m p).re : ℂ) + (m p).im * Complex.I = m p := Complex.re_add_im _
    have h4 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    conv_rhs => rw [← h3]
    push_cast
    field_simp

private theorem ob_const {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ s, cis (f s) = 1) (s s' : ℝ) : f s = f s' := by
  have h1 : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun s => cis_loc (hf.tendsto s) (Eventually.of_forall h) (h s)
  exact h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1} {Tb : ℝ × ℂ → V 1} {c : ℝ}
private theorem Nt_deriv (hf : Fr P a b) (t : ℝ) (u : ℂ) : HasDerivAt (fun s => Nt a b s u) (deriv (fun s => Nt a b s u) t) t :=
  (((Nt_smooth hf).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt

/-- the linearized field, first form -/
private theorem Tube.lin2 (h : Tube P a b Tb c) (hH : IsStrictlyStarShapedLevel H) (hf : Fr P a b) {J : V 1 → V 1 →L[ℝ] V 1}
    (hJ : IsCompatibleXiStructure H J) {A : ℝ × ℂ → ℝ × ℂ} (hA : ContDiff ℝ ∞ A)
    (A1 : ∀ t w, ‖w‖ < c / 2 → fderiv ℝ Tb (t, w) (A (t, w)) = reeb H (Tb (t, w))) (A0 : ∀ t, A (t, 0) = (1 / P.T, 0)) (t : ℝ) (u : ℂ) :
    (1 / P.T) • deriv (fun s => Nt a b s u) t + Nt a b t (fderiv ℝ A (t, 0) (0, u)).2 = fderiv ℝ (reeb H) (P.x (P.T * t)) (Nt a b t u) := by
  have h1 := h.lin hH hf hA A1 A0 t u
  have h2 := ob_xi_deriv hH hJ (fun s => Nt_xi hf s u) (Nt_deriv hf t u)
  have hT := P.T_pos.ne'
  set α := (fderiv ℝ A (t, 0) (0, u)).1
  have h3 : (α * P.T) • reeb H (P.x (P.T * t)) = (1 / P.T) • (P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (Nt a b t u) - deriv (fun s => Nt a b s u) t) -
      Nt a b t (fderiv ℝ A (t, 0) (0, u)).2 := by
    rw [← h1, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hT, one_smul]; abel
  have h4 := congrArg (liouvilleCLM (P.x (P.T * t))) h3
  rw [map_smul, map_sub, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, h2.1, (Nt_xi hf t _).1,
    (ka_reeb_spec H hH _ (P.mem _)).2.1, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero] at h4
  rw [h4, zero_smul, zero_add] at h1
  exact h1

private theorem ob_eig (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {μ : ℝ} {v : ℝ → V 1}
    (hv : IsAsymptoticEigen J P μ v) : Fr P v (fun t => J (P.x (P.T * t)) (v t)) ∧
      ∀ t, P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (v t) - deriv v t = -(μ • J (P.x (P.T * t)) (v t)) := by
  obtain ⟨Z, hZ, -⟩ := exists_unitaryXiFrame_hasXiLoopWind_iff H hH J hJ P
  have hx : ContDiff ℝ ∞ P.x := ReebOrbit.contDiff_x H hH P
  have hxi := hv.1.2.2
  have hne := isAsymptoticEigen_apply_ne_zero_of_unitaryXiFrame hH hZ hv
  have hJJ : ∀ t w, IsInXi H (P.x (P.T * t)) w → J (P.x (P.T * t)) (J (P.x (P.T * t)) w) = -w := fun t w hw => (hJ.2 _ (P.mem _) w w hw hw).2.1
  refine ⟨⟨hv.1.1, ?_, hv.1.2.1, fun t => ?_, hxi, fun t => (hJ.2 _ (P.mem _) _ _ (hxi t) (hxi t)).1, fun t => (hJ.2 _ (P.mem _) _ _ (hxi t) (hxi t)).2.2.1 (hne t)⟩, fun t => ?_⟩
  · exact (hJ.1.comp (hx.comp (contDiff_const.mul contDiff_id))).clm_apply hv.1.1
  · simp only [mul_add, mul_one, P.periodic]; rw [hv.1.2.1 t]
  · have h1 := hv.2.2 t
    have h2 := ob_xi_deriv hH hJ hxi ((hv.1.1.differentiable (by simp) t).hasDerivAt)
    rw [asympOp, neg_add_eq_sub] at h1
    have h3 := hJJ t _ h2
    rw [h1, map_smul] at h3
    rw [h3, neg_neg]

/-- complex structure on `Vec 1` -/
private theorem vecToC_comb (e : CauchyRiemannIndex.Vec 1) (w : ℂ) :
    vecToC (w.re • e + w.im • Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) e) = w * vecToC e := by
  apply Complex.ext <;> simp [vecToC, CauchyRiemannIndex.J₀, Matrix.toLpLin_apply, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Function.comp] <;> ring

/-- Every solution turns relative to the eigenvector. -/
private theorem Tube.gain {J : V 1 → V 1 →L[ℝ] V 1} {u : ℂ → V 1} {μ : ℝ} {v : ℝ → V 1}
    (h : Tube P v (fun t => J (P.x (P.T * t)) (v t)) Tb c) (hH : IsStrictlyStarShapedLevel H)
    (hJ : IsCompatibleXiStructure H J) (hcz : P.IsCZAtLeast 3) (hv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) (hw : HasXiLoopWind P v 1)
    {A : ℝ × ℂ → ℝ × ℂ} (hA : ContDiff ℝ ∞ A)
    (A1 : ∀ t w, ‖w‖ < c / 2 → fderiv ℝ Tb (t, w) (A (t, w)) = reeb H (Tb (t, w))) (A0 : ∀ t, A (t, 0) = (1 / P.T, 0)) :
    (∀ t, (fderiv ℝ A (t, 0) (0, 1)).2 = ((-μ / P.T : ℝ) : ℂ) * Complex.I) ∧
    ∃ ρ > 0, ∃ C : ℝ, ∀ (t₀ : ℝ) (x : ℝ → ℝ),
      (∀ s, HasDerivAt x (((fderiv ℝ A (t₀ + 1 / P.T * s, 0) (0, cis (x s))).2 * cis (-x s)).im / (2 * Real.pi)) s) →
      ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀ := by
  have hT := P.T_pos
  obtain ⟨hf, he⟩ := ob_eig hH hJ hv.1
  set b : ℝ → V 1 := fun t => J (P.x (P.T * t)) (v t) with hb
  have hlin := h.lin2 hH hf hJ hA A1 A0
  have hN1 : ∀ t, Nt v b t 1 = v t := fun t => by simp [Nt]
  constructor
  · intro t
    have h1 := hlin t 1
    have h2 : (fun s => Nt v b s 1) = v := funext hN1
    rw [h2, hN1] at h1
    refine Nt_inj' hf t ?_
    have h3 : Nt v b t (((-μ / P.T : ℝ) : ℂ) * Complex.I) = (-μ / P.T) • b t := by
      simp only [Nt, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_smul, zero_add]
    rw [h3]
    have h4 : Nt v b t (fderiv ℝ A (t, 0) (0, 1)).2 = (1 / P.T) • (P.T • fderiv ℝ (reeb H) (P.x (P.T * t)) (v t) - deriv v t) := by
      rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hT.ne', one_smul, ← h1, one_div]; abel
    rw [h4, he, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  obtain ⟨Z, hZ, hwind⟩ := exists_unitaryXiFrame_hasXiLoopWind_iff H hH J hJ P
  obtain ⟨S, hS, -, hSA, -⟩ := (asympOp_frame_bridge H hH J hJ P).2 Z hZ
  obtain ⟨E, E1, E2, E3, E4, -⟩ := exists_page_direction_of_hasAsymptoticEigenvector H hH J P u μ v hv Z hZ
  have hEw : HasLoopWind (fun t => vecToC (E t)) 1 := (hwind E E1 E2 E3 1).1 (by rw [← funext E4]; exact hw)
  obtain ⟨r, hr, C, hgain⟩ := exists_angle_gain_of_isCZAtLeast_three H hH J hJ P hcz Z hZ hwind S hS hSA _ hEw
  obtain ⟨-, -, hE0, β, hβ, hβE, -⟩ := hEw
  have Zinj : ∀ t e e', Z t e = Z t e' → e = e' := by
    intro t e e' hee
    have h1 : Z t (e - e') = 0 := by rw [map_sub, hee, sub_self]
    have h2 := (hZ.2.2 t).2.2.2 (e - e') (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (e - e'))
    rw [h1] at h2
    have h3 : ∀ v : V 1, omega0 0 v = 0 := fun v => by have := ka_om_smul_left (0 : ℝ) (0 : V 1) v; simpa using this
    rw [h3] at h2
    have h4 := inner_self_eq_zero.1 h2.symm
    have h5 := vecToC_comb (e - e') Complex.I
    rw [h4] at h5
    have h6 : vecToC (e - e') = 0 := by
      have h7 : vecToC (0 : CauchyRiemannIndex.Vec 1) = 0 := by apply Complex.ext <;> simp [vecToC]
      simp only [Complex.I_re, zero_smul, smul_zero, add_zero, h7] at h5
      exact (mul_eq_zero.1 h5.symm).resolve_left Complex.I_ne_zero
    have h7 := congrArg Complex.re h6
    have h8 := congrArg Complex.im h6
    refine sub_eq_zero.1 ?_
    ext i
    rcases i with i | i <;> fin_cases i
    · exact h7
    · exact h8
  refine ⟨r / P.T / (2 * Real.pi), by positivity, C / (2 * Real.pi), fun t₀ x hx s₀ s₁ hs => ?_⟩
  -- the solution of the linear equation with angle `x`
  let L : ℝ → ℂ →L[ℝ] ℂ := fun s => (ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ A (t₀ + 1 / P.T * s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
  have hLc : Continuous L := by
    have h1 : Continuous fun s : ℝ => fderiv ℝ A (t₀ + 1 / P.T * s, 0) := (hA.continuous_fderiv (by simp)).comp (by fun_prop)
    exact continuous_const.clm_comp (h1.clm_comp continuous_const)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun s => (hx s).continuousAt
  let m : ℝ → ℂ := fun s => L s (cis (x s)) * cis (-x s)
  have hmc : Continuous m := (hLc.clm_apply (cis_smooth.continuous.comp hxc)).mul (cis_smooth.continuous.comp hxc.neg)
  let ρ : ℝ → ℝ := fun s => Real.exp (∫ σ in (0 : ℝ)..s, (m σ).re)
  have hρ : ∀ s, HasDerivAt ρ (ρ s * (m s).re) s := fun s => by
    have := (Complex.continuous_re.comp hmc).integral_hasStrictDerivAt 0 s
    exact this.hasDerivAt.exp
  have hρ0 : ∀ s, 0 < ρ s := fun s => Real.exp_pos _
  let w : ℝ → ℂ := fun s => (ρ s : ℂ) * cis (x s)
  have hwd : ∀ s, HasDerivAt w (L s (w s)) s := fun s => by
    refine (((hρ s).ofReal_comp).mul (HasDerivAt.scomp s (cis_deriv _) (hx s))).congr_deriv ?_
    have h1 : L s (w s) = (ρ s : ℂ) * (m s * cis (x s)) := by
      simp only [w, m]
      rw [← Complex.real_smul, map_smul, Complex.real_smul, mul_assoc (L s _), cis_neg, mul_one]
    have h2 : ((fderiv ℝ A (t₀ + 1 / P.T * s, 0) (0, cis (x s))).2 * cis (-x s)) = m s := rfl
    have h3 : ((m s).re : ℂ) + (m s).im * Complex.I = m s := Complex.re_add_im _
    have h4 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [h1, h2]
    simp only [Complex.real_smul, Function.comp]
    conv_rhs => rw [← h3]
    push_cast
    field_simp
  have htt : ∀ s, P.T * (t₀ + 1 / P.T * s) = P.T * t₀ + s := fun s => by field_simp
  -- as a solution of the linearized Reeb equation
  let η : ℝ → V 1 := fun s => Nt v b (t₀ + 1 / P.T * s) (w s)
  have hη : ∀ s, HasDerivAt η (fderiv ℝ (reeb H) (P.x (P.T * t₀ + s)) (η s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => t₀ + 1 / P.T * s) (1 / P.T) s := by simpa using ((hasDerivAt_id' s).const_mul (1 / P.T)).const_add t₀
    have h2 := ob_curve ((Nt_smooth hf).differentiable (by simp) (t₀ + 1 / P.T * s, w s)) (h1.prodMk (hwd s)) rfl
    refine h2.congr_deriv ?_
    have d := (Nt_smooth hf).differentiable (by simp) (t₀ + 1 / P.T * s, w s)
    have e1 : fderiv ℝ (fun q : ℝ × ℂ => Nt v b q.1 q.2) (t₀ + 1 / P.T * s, w s) (1, 0) = deriv (fun σ => Nt v b σ (w s)) (t₀ + 1 / P.T * s) :=
      (ob_curve d ((hasDerivAt_id' (t₀ + 1 / P.T * s)).prodMk (hasDerivAt_const (t₀ + 1 / P.T * s) (w s))) rfl).deriv.symm
    have e2 : ∀ y, fderiv ℝ (fun q : ℝ × ℂ => Nt v b q.1 q.2) (t₀ + 1 / P.T * s, w s) (0, y) = Nt v b (t₀ + 1 / P.T * s) y := fun y => by
      have b1 : HasDerivAt (fun σ : ℝ => w s + σ • y) y 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add (w s)
      have b2 := ob_curve d ((hasDerivAt_const (0 : ℝ) (t₀ + 1 / P.T * s)).prodMk b1) (by simp)
      refine b2.unique ?_
      have b3 : HasDerivAt (fun σ : ℝ => Nt v b (t₀ + 1 / P.T * s) (w s) + σ • Nt v b (t₀ + 1 / P.T * s) y) (Nt v b (t₀ + 1 / P.T * s) y) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Nt v b (t₀ + 1 / P.T * s) y)).const_add (Nt v b (t₀ + 1 / P.T * s) (w s))
      refine b3.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
      simp only [Nt_add, Nt_smul]
    have e3 : ((1 / P.T, L s (w s)) : ℝ × ℂ) = (1 / P.T) • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), L s (w s)) := by simp
    rw [e3, map_add, map_smul, e1, e2, ← htt]
    exact hlin _ _
  obtain ⟨ζ₀, hζ₀⟩ := (hZ.2.2 t₀).2.1 _ (Nt_xi hf t₀ (w 0))
  obtain ⟨ζ, h0, hζ⟩ := ob_lin hS.1 t₀ ζ₀
  have hZζ : ∀ s, HasDerivAt (fun s => Z (t₀ + 1 / P.T * s) (ζ (t₀ + 1 / P.T * s)))
      (fderiv ℝ (reeb H) (P.x (P.T * t₀ + s)) (Z (t₀ + 1 / P.T * s) (ζ (t₀ + 1 / P.T * s)))) s := by
    intro s
    have h1 := (hasDerivAt_unitaryFrame_apply_of_linearized H hH J P Z hZ S hS hSA ζ hζ (P.T * t₀ + s)).comp_const_add (P.T * t₀) s
    have h2 : ∀ s, (P.T * t₀ + s) / P.T = t₀ + 1 / P.T * s := fun s => by field_simp
    simp only [h2] at h1
    exact h1
  have hB : Continuous fun s => fderiv ℝ (reeb H) (P.x (P.T * t₀ + s)) := by
    rw [continuous_iff_continuousAt]; intro s
    have h1 := ((ka_reeb_contDiffAt H hH _ (P.mem (P.T * t₀ + s))).fderiv_right (m := ∞) (by simp)).continuousAt
    exact ContinuousAt.comp (f := fun s => P.x (P.T * t₀ + s)) h1
      (((ReebOrbit.contDiff_x H hH P).continuous.comp (continuous_const.add continuous_id)).continuousAt)
  have heq : η = fun s => Z (t₀ + 1 / P.T * s) (ζ (t₀ + 1 / P.T * s)) :=
    (AsymptoticOperator.linearODE_existsUnique _ hB (η 0)).unique ⟨rfl, hη⟩ ⟨by simp only [mul_zero, add_zero, h0, hζ₀, η], hZζ⟩
  have hvec : ∀ s, vecToC (ζ (t₀ + 1 / P.T * s)) = w s * vecToC (E (t₀ + 1 / P.T * s)) := by
    intro s
    rw [← vecToC_comb]
    congr 1
    refine Zinj (t₀ + 1 / P.T * s) _ _ ?_
    rw [← congrFun heq s, map_add, map_smul, map_smul, ← (hZ.2.2 _).2.2.1, ← E4]
    rfl
  have hζne : ∃ t, ζ t ≠ 0 := by
    refine ⟨t₀ + 1 / P.T * 0, fun h1 => ?_⟩
    have h2 := hvec 0
    have h7 : vecToC (0 : CauchyRiemannIndex.Vec 1) = 0 := by apply Complex.ext <;> simp [vecToC]
    rw [h1, h7] at h2
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ0 0).ne') (cis_ne _)) (hE0 _) h2.symm
  obtain ⟨θ, hθ, hθζ, hθg⟩ := hgain ζ hζ hζne
  have hg := hθg β hβ hβE
  let f : ℝ → ℝ := fun s => (θ (t₀ + 1 / P.T * s) - β (t₀ + 1 / P.T * s)) / (2 * Real.pi) - x s
  have hfc : Continuous f := (((hθ.comp (by fun_prop)).sub (hβ.comp (by fun_prop))).div_const _).sub hxc
  have hexp : ∀ y : ℝ, cis (y / (2 * Real.pi)) = Complex.exp ((y : ℂ) * Complex.I) := fun y => by
    rw [cis]; congr 3; field_simp
  have hf1 : ∀ s, cis (f s) = 1 := by
    intro s
    set t := t₀ + 1 / P.T * s
    have h1 : vecToC (ζ t) = w s * vecToC (E t) := hvec s
    have h2 : ‖vecToC (ζ t)‖ = ρ s * ‖vecToC (E t)‖ := by
      rw [h1, norm_mul]; congr 1
      simp only [w]; rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0 s)]
    have h3 := hθζ t
    rw [h2, h1] at h3
    have h3' : w s * vecToC (E t) = w s * ((‖vecToC (E t)‖ : ℂ) * Complex.exp ((β t : ℂ) * Complex.I)) := congrArg _ (hβE t)
    rw [h3', ← hexp, ← hexp] at h3
    have hn : (ρ s : ℂ) * (‖vecToC (E t)‖ : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ0 s).ne') (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hE0 t)))
    have h4 : cis (x s + β t / (2 * Real.pi)) = cis (θ t / (2 * Real.pi)) := by
      apply mul_left_cancel₀ hn
      rw [cis_add]
      simp only [w] at h3
      push_cast at h3
      rw [← h3]; ring
    have h5 : θ t / (2 * Real.pi) = f s + (x s + β t / (2 * Real.pi)) := by simp only [f]; ring
    rw [h5, cis_add (f s)] at h4
    exact (mul_right_cancel₀ (cis_ne _) (by rw [one_mul]; exact h4)).symm
  have hfe := ob_const hfc hf1 s₀ s₁
  have hgg := hg (t₀ + 1 / P.T * s₀) (t₀ + 1 / P.T * s₁) (by gcongr)
  simp only [f] at hfe
  have hpi : 0 < 2 * Real.pi := by positivity
  have e1 : x s₁ - x s₀ = ((θ (t₀ + 1 / P.T * s₁) - β (t₀ + 1 / P.T * s₁)) - (θ (t₀ + 1 / P.T * s₀) - β (t₀ + 1 / P.T * s₀))) / (2 * Real.pi) := by
    rw [sub_div]; linarith
  rw [e1, le_div_iff₀ hpi]
  refine le_trans (le_of_eq ?_) hgg
  field_simp
  ring

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the global Reeb flow -/
private structure RF (H : V 1 → ℝ) (Φ : ℝ → V 1 → V 1) : Prop where
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ t, ∀ x, H x = 1 → fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x)

private theorem RF.total {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : RF H Φ) (t : ℝ) {x : V 1} (hx : H x = 1) (s : ℝ) (v : V 1) :
    fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (s, v) = s • reeb H (Φ t x) + fderiv ℝ (Φ t) x v := by
  have d := R.sm.differentiable (by simp) (t, x)
  have e1 := (ob_curve d ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl).unique (R.der t x hx)
  have e2 : fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x) (0, v) = fderiv ℝ (Φ t) x v := by
    have h1 : HasFDerivAt (Φ t) ((fderiv ℝ (fun p : ℝ × V 1 => Φ p.1 p.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (V 1))) x :=
      HasFDerivAt.comp x (f := fun y : V 1 => ((t, y) : ℝ × V 1)) d.hasFDerivAt ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    rw [h1.fderiv]; rfl
  have : ((s, v) : ℝ × V 1) = s • ((1 : ℝ), (0 : V 1)) + ((0 : ℝ), v) := by simp
  rw [this, map_add, map_smul, e1, e2]

/-- local trajectories are given by the flow -/
private theorem RF.uniq {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (R : RF H Φ) {y : ℝ → V 1} {M : ℝ} (hy : ∀ s, |s| < M → H (y s) = 1 ∧ HasDerivAt y (reeb H (y s)) s)
    {s : ℝ} (hs : |s| < M) : y s = Φ s (y 0) := by
  have hd : ∀ s, |s| < M → HasDerivAt (fun s => Φ (-s) (y s)) 0 s := fun s hs => by
    have h1 := ob_curve (R.sm.differentiable (by simp) (-s, y s)) ((hasDerivAt_neg s).prodMk (hy s hs).2) rfl
    rw [R.total _ (hy s hs).1, R.inv _ _ (hy s hs).1, neg_one_smul, neg_add_cancel] at h1
    exact h1
  have hm : ∀ s, s ∈ Ioo (-M) M ↔ |s| < M := fun s => abs_lt.symm
  have h2 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun s hs => (hd s ((hm s).1 hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s ((hm s).1 hs)).deriv) ((hm s).2 hs) ((hm 0).2 (by rw [abs_zero]; exact (abs_nonneg s).trans_lt hs))
  simp only [neg_zero, R.zero] at h2
  rw [← h2, R.grp, add_neg_cancel, R.zero]

/-- uniformity for periodic functions vanishing on `r = 0` -/
private theorem ob_unif3 {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ × ℝ × ℝ → E} (hg : Continuous g) (h0 : ∀ s t x, g (s, t, x, 0) = 0)
    (hp : ∀ s t x r, g (s, t + 1, x, r) = g (s, t, x, r)) (hq : ∀ s t x r, g (s, t, x + 1, r) = g (s, t, x, r)) (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ s t x r, |s| ≤ M → |r| ≤ ε → ‖g (s, t, x, r)‖ < ρ := by
  let g' : (ℝ × ℝ × ℝ) × ℝ → E := fun p => g (p.1.1, p.1.2.1, p.1.2.2, p.2)
  have hg' : Continuous g' := hg.comp (by fun_prop)
  obtain ⟨A, B, hA, hB, hA1, hB1, hAB⟩ := generalized_tube_lemma (s := Icc (-M) M ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (isCompact_singleton (x := (0 : ℝ))) (isOpen_lt hg'.norm continuous_const : IsOpen {p | ‖g' p‖ < ρ})
    (by
      rintro ⟨⟨s, t, x⟩, r⟩ ⟨-, hr⟩
      have hr' : r = 0 := hr
      subst hr'
      change ‖g (s, t, x, 0)‖ < ρ
      rw [h0, norm_zero]; exact hρ)
  obtain ⟨c, hc, h1⟩ := Metric.isOpen_iff.1 hB 0 (hB1 rfl)
  refine ⟨c / 2, by positivity, fun s t x r hs hr => ?_⟩
  have h2 : ‖g (s, Int.fract t, Int.fract x, r)‖ < ρ :=
    @hAB ((s, Int.fract t, Int.fract x), r) ⟨hA1 ⟨abs_le.1 hs, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
      h1 (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)⟩
  have p1 : Function.Periodic (fun t => g (s, t, x, r)) 1 := fun t => hp s t x r
  have p2 : Function.Periodic (fun x => g (s, Int.fract t, x, r)) 1 := fun x => hq s _ x r
  have a := p1.sub_int_mul_eq ⌊t⌋ (x := t)
  have b := p2.sub_int_mul_eq ⌊x⌋ (x := x)
  simp only [mul_one] at a b
  rw [← a]
  change ‖g (s, Int.fract t, x, r)‖ < ρ
  rw [← b]; exact h2

/-- the point with angular coordinates `(t, x, r)` -/
private noncomputable def pw (p : ℝ × ℝ × ℝ) : ℝ × ℂ := (p.1, (p.2.2 : ℂ) * cis p.2.1)

private theorem pw_norm (p : ℝ × ℝ × ℝ) : ‖(pw p).2‖ = |p.2.2| := by
  simp only [pw]; rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- the Reeb flow in angular coordinates near `P` -/
private structure BU (Φ : ℝ → V 1 → V 1) (Tb : ℝ × ℂ → V 1) (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ) : Prop where
  sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2)
  zero : ∀ p, φ 0 p = p
  grp : ∀ s t p, φ s (φ t p) = φ (s + t) p
  eqv : ∀ s t x r (m n : ℤ), φ s (t + m, x + n, r) = ((φ s (t, x, r)).1 + m, (φ s (t, x, r)).2.1 + n, (φ s (t, x, r)).2.2)
  r0 : ∀ s t x, (φ s (t, x, 0)).2.2 = 0
  ssm : ContDiff ℝ ∞ σ
  sfl : ∀ s p, σ (φ s p) = σ p + s
  s0 : ∀ p, σ p = 0 ↔ p.2.1 = 0
  spos : ∀ p, 0 < σ p ↔ 0 < p.2.1
  sper : ∀ t x r, σ (t + 1, x, r) = σ (t, x, r)
  sder : ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x
  conj : ∀ M ρ, 0 < ρ → ∃ ε > 0, ∀ s p, |s| ≤ M → |p.2.2| ≤ ε → |(φ s p).2.2| < ρ ∧ Φ s (Tb (pw p)) = Tb (pw (φ s p))

private theorem exists_BU {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {P : ReebOrbit H}
    (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3) {u : ℂ → V 1} {μ : ℝ} {v : ℝ → V 1} (hv : HasAsymptoticEigenvector H J u cylInf P 1 μ v)
    (hw : HasXiLoopWind P v 1) {Φ : ℝ → V 1 → V 1} (R : RF H Φ) :
    ∃ Tb c φ σ, Tube P v (fun t => J (P.x (P.T * t)) (v t)) Tb c ∧ BU Φ Tb φ σ := by
  have hT := P.T_pos
  obtain ⟨hf, -⟩ := ob_eig hH hJ hv.1
  obtain ⟨Tb, c, h⟩ := exists_tube hH hP hf
  have hc := h.cpos
  obtain ⟨A, hA, A1, Ap, A0⟩ := h.field hH
  obtain ⟨X, hX, Xp, X0, Xg⟩ := ob_blow hA Ap A0
  obtain ⟨L1, ρ, hρ, C, hgain⟩ := h.gain hH hJ hcz hv hw hA A1 A0
  obtain ⟨S, hS, S1, -, S2, K₀, hK₀⟩ := ob_sat
  have hS0 : S 0 = 0 := S1 0 (by simp)
  have hμ : μ < 0 := by have := hv.2.1; linarith
  obtain ⟨ε₀, hε₀, N, hN, hg⟩ := ob_gain hX Xp (c := 1 / P.T) (fun t x => by rw [X0]; exact ⟨rfl, rfl⟩) (fun t => by
    rw [X0]
    simp only [cis_zero, neg_zero, mul_one, L1, Complex.im_ofReal_mul, Complex.I_im]
    have : 0 < -μ / P.T := div_pos (by linarith) hT
    positivity) hρ (C := C) (fun t₀ x hx => hgain t₀ x fun s => by have := hx s; rw [X0] at this; exact this) hS hS0 S2 hK₀
  obtain ⟨⟨K, B, hK, hB⟩, hcr, hgg⟩ := hg ε₀ hε₀ le_rfl
  let Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => X (p.1, p.2.1, ε₀ * S (p.2.2 / ε₀))
  have hY : ContDiff ℝ ∞ Y := hX.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.mul (hS.comp ((contDiff_snd.comp contDiff_snd).div_const _)))))
  have Yp : Per2 Y := ⟨fun t x r => Xp.1 _ _ _, fun t x r => Xp.2 _ _ _⟩
  have Y0 : ∀ t x, Y (t, x, 0) = X (t, x, 0) := fun t x => by simp only [Y, zero_div, hS0, mul_zero]
  have Yid : ∀ p, |p.2.2| ≤ ε₀ → Y p = X p := fun p hp => by
    simp only [Y]
    rw [S1 _ (by rw [abs_div, abs_of_pos hε₀, div_le_one hε₀]; exact hp), mul_div_cancel₀ _ hε₀.ne']
  obtain ⟨φ, σ, f1, f2, f3, f4, f5, σ1, σ2, σ3, σ4, σ5, σ6⟩ := ob_sigma hY Yp hK hB (c := 1 / P.T) (fun t x => by rw [Y0, X0]; exact ⟨rfl, rfl⟩) hcr hN hgg
  have eqv : ∀ s t x r (m n : ℤ), φ s (t + m, x + n, r) = ((φ s (t, x, r)).1 + m, (φ s (t, x, r)).2.1 + n, (φ s (t, x, r)).2.2) := by
    intro s t x r m n
    have h1 := f5 (fun s => φ s (t, x, r) + ((m : ℝ), (n : ℝ), (0 : ℝ))) (fun s => by
      refine ((f4 s (t, x, r)).add_const _).congr_deriv ?_
      set q := φ s (t, x, r)
      have : q + ((m : ℝ), (n : ℝ), (0 : ℝ)) = (q.1 + m, q.2.1 + n, q.2.2) := Prod.ext rfl (Prod.ext rfl (add_zero _))
      rw [this]; exact (Yp.int m n _ _ _).symm) s
    simp only [f2, Prod.mk_add_mk, add_zero] at h1
    rw [← h1]; exact Prod.ext rfl (Prod.ext rfl (add_zero _))
  have r0 : ∀ s t x, (φ s (t, x, 0)).2.2 = 0 := by
    -- solution inside `r = 0`
    intro s t x
    have hY' : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((Y (q.1, q.2, 0)).1, (Y (q.1, q.2, 0)).2.1) := by
      have : ContDiff ℝ ∞ fun q : ℝ × ℝ => Y (q.1, q.2, 0) := hY.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      exact (contDiff_fst.comp this).prodMk (contDiff_fst.comp (contDiff_snd.comp this))
    have hi : LipschitzWith 1 fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) := LipschitzWith.of_dist_le_mul fun p q => by
      simp [Prod.dist_eq]
    have hpr : LipschitzWith 1 fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ) := LipschitzWith.of_dist_le_mul fun p q => by
      simp only [Prod.dist_eq, NNReal.coe_one, one_mul]
      exact max_le_max le_rfl (le_max_left _ _)
    have hK' := (hpr.comp hK).comp hi
    have hB' : ∀ q : ℝ × ℝ, ‖((Y (q.1, q.2, 0)).1, (Y (q.1, q.2, 0)).2.1)‖ ≤ B := fun q =>
      le_trans (max_le_max le_rfl (le_max_left _ _)) (hB (q.1, q.2, 0))
    obtain ⟨ψ, -, ψ0, -, ψd, -⟩ := ob_flow hY' hK' hB'
    have h1 := f5 (fun s => ((ψ s (t, x)).1, (ψ s (t, x)).2, 0)) (fun s => by
      have d := ψd s (t, x)
      have d1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ψ s (t, x))).comp_hasDerivAt s d
      have d2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ψ s (t, x))).comp_hasDerivAt s d
      refine (d1.prodMk (d2.prodMk (hasDerivAt_const s (0 : ℝ)))).congr_deriv ?_
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change 0 = (Y ((ψ s (t, x)).1, (ψ s (t, x)).2, 0)).2.2
      rw [Y0, X0]) s
    simp only [ψ0] at h1
    rw [← h1]
  refine ⟨Tb, c, φ, σ, h, f1, f2, f3, eqv, r0, σ1, σ2, σ3, σ4, σ5, σ6, fun M ρ' hρ' => ?_⟩
  have hgc : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (φ p.1 p.2).2.2 := continuous_snd.comp (continuous_snd.comp f1.continuous)
  obtain ⟨ε, hε, h1⟩ := ob_unif3 hgc (fun s t x => r0 s t x) (fun s t x r => by have := eqv s t x r 1 0; simp only [Int.cast_one, Int.cast_zero, add_zero] at this; simp only [this])
    (fun s t x r => by have := eqv s t x r 0 1; simp only [Int.cast_one, Int.cast_zero, add_zero] at this; simp only [this]) (M + 1)
    (lt_min hρ' (lt_min hε₀ (by positivity : 0 < c / 2)))
  refine ⟨ε, hε, fun s p hs hp => ?_⟩
  have h2 : ∀ s, |s| < M + 1 → |(φ s p).2.2| < min ρ' (min ε₀ (c / 2)) := fun s hs => h1 s p.1 p.2.1 p.2.2 hs.le hp
  refine ⟨(h2 s (by linarith)).trans_le (min_le_left _ _), ?_⟩
  have h3 := R.uniq (y := fun s => Tb (pw (φ s p))) (M := M + 1) (fun s hs => ⟨h.lev _, ?_⟩) (s := s) (by linarith)
  · simp only [f2] at h3; exact h3.symm
  · have h4 := h2 s hs
    have h5 := Xg (fun s => φ s p) s (by rw [← Yid _ (h4.le.trans ((min_le_right _ _).trans (min_le_left _ _)))]; exact f4 s p)
    have h6 := ob_curve (h.sm.differentiable (by simp) _) h5 rfl
    have h7 := A1 (pw (φ s p)).1 (pw (φ s p)).2 (by rw [pw_norm]; exact h4.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← h7]; exact h6

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- uniformity along a periodic zero section -/
private theorem ob_unifE {E : Type*} [NormedAddCommGroup E] {U : Set (ℝ × E)} (hU : IsOpen U) (h0 : ∀ t, (t, (0 : E)) ∈ U)
    (hp : ∀ t w, (t + 1, w) ∈ U ↔ (t, w) ∈ U) : ∃ c > 0, ∀ t w, ‖w‖ < c → (t, w) ∈ U := by
  obtain ⟨A, B, hA, hB, hA1, hB1, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : E))) hU
    (by rintro ⟨t, w⟩ ⟨-, hw⟩; have hw' : w = 0 := hw
        subst hw'; exact h0 t)
  obtain ⟨c, hc, h1⟩ := Metric.isOpen_iff.1 hB 0 (hB1 rfl)
  refine ⟨c, hc, fun t w hw => ?_⟩
  have h2 : (Int.fract t, w) ∈ U := hAB ⟨hA1 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, h1 (mem_ball_zero_iff.2 hw)⟩
  have h3 : ∀ s, ((s + 1, w) ∈ U) = ((s, w) ∈ U) := fun s => propext (hp s w)
  have h4 : Function.Periodic (fun s => (s, w) ∈ U) 1 := h3
  have := h4.int_mul ⌊t⌋ (Int.fract t)
  simp only [mul_one, Int.fract_add_floor] at this
  exact this.symm ▸ h2

private theorem cylInf_eq (s t : ℝ) : cylInf s t = (Real.exp (2 * Real.pi * s) : ℂ) * cis t := by
  simp only [cylInf, ccwLoop, cis]

private theorem cylInf_norm (s t : ℝ) : ‖cylInf s t‖ = Real.exp (2 * Real.pi * s) := by
  rw [cylInf_eq, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- the logarithm of a point of the plane -/
private noncomputable def lg (z : ℂ) : ℝ × ℝ := (Real.log ‖z‖ / (2 * Real.pi), z.arg / (2 * Real.pi))

private theorem cylInf_lg {z : ℂ} (hz : z ≠ 0) : cylInf (lg z).1 (lg z).2 = z := by
  have h1 : 2 * Real.pi * (Real.log ‖z‖ / (2 * Real.pi)) = Real.log ‖z‖ := by field_simp
  have h2 : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by field_simp
  rw [cylInf_eq, lg, cis, h2, h1, Real.exp_log (norm_pos_iff.2 hz)]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem lg_fst (s t : ℝ) : (lg (cylInf s t)).1 = s := by
  rw [lg, cylInf_norm, Real.log_exp]; field_simp

private theorem lg_snd (s t : ℝ) : ∃ n : ℤ, (lg (cylInf s t)).2 = t + n := by
  have hz : cylInf s t ≠ 0 := norm_pos_iff.1 (by rw [cylInf_norm]; exact Real.exp_pos _)
  have h1 := cylInf_lg hz
  rw [lg_fst, cylInf_eq, cylInf_eq] at h1
  have h2 := mul_left_cancel₀ (by exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h1
  exact cis_eq h2.symm

/-- the pair of a complex number -/
private noncomputable def pr : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM

private theorem pr_norm (z : ℂ) : ‖pr z‖ ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private theorem ob_desc_cyl {f : ℝ × ℝ → F} (hp : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) : f (lg (cylInf s t)) = f (s, t) := by
  obtain ⟨n, hn⟩ := lg_snd s t
  have h1 : lg (cylInf s t) = (s, t + n) := Prod.ext (lg_fst s t) hn
  have h2 : Function.Periodic (fun t => f (s, t)) 1 := hp s
  have := h2.int_mul n t
  simp only [mul_one] at this
  rw [h1]; exact this

/-- a periodic function on the cylinder as a function on the plane -/
private theorem ob_desc {f : ℝ × ℝ → F} {s₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi s₁ ×ˢ univ)) (hp : ∀ s t, f (s, t + 1) = f (s, t)) {z : ℂ}
    (hz : z ≠ 0) (hz1 : s₁ < (lg z).1) :
    ContDiffAt ℝ ∞ (fun z => f (lg z)) z ∧ ∀ v, fderiv ℝ (fun z => f (lg z)) z v = fderiv ℝ f (lg z) (pr (v / (2 * Real.pi * z))) := by
  let L : ℂ → ℝ × ℝ := fun y => lg z + pr (Complex.log (y / z) / (2 * Real.pi))
  have h1 : z / z ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  have hL : ContDiffAt ℝ ∞ L z := by
    have a1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / z)) z :=
      ContDiffAt.comp z (g := Complex.log) (f := fun w : ℂ => w / z) ((Complex.contDiffAt_log h1).restrict_scalars ℝ) (contDiff_id.div_const _).contDiffAt
    exact contDiffAt_const.add (pr.contDiff.contDiffAt.comp z (a1.div_const _))
  have hL0 : L z = lg z := by simp only [L]; rw [div_self hz, Complex.log_one, zero_div, map_zero, add_zero]
  have hLd : ∀ v, fderiv ℝ L z v = pr (v / (2 * Real.pi * z)) := by
    intro v
    have b1 : HasDerivAt (fun y : ℂ => Complex.log (y / z) / (2 * Real.pi)) (1 / z / (z / z) / (2 * Real.pi)) z :=
      (((hasDerivAt_id' z).div_const z).clog h1).div_const _
    have b2 : HasFDerivAt L (pr.comp ((ContinuousLinearMap.toSpanSingleton ℂ (1 / z / (z / z) / (2 * Real.pi) : ℂ)).restrictScalars ℝ)) z :=
      (HasFDerivAt.comp z (g := pr) pr.hasFDerivAt (b1.hasFDerivAt.restrictScalars ℝ)).const_add (lg z)
    rw [b2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    congr 1
    rw [div_self hz]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hev : (fun z => f (lg z)) =ᶠ[𝓝 z] fun y => f (L y) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    have c1 : y = cylInf (L y).1 (L y).2 := by
      have e1 : y / z ≠ 0 := div_ne_zero hy hz
      have e2 : cylInf (L y).1 (L y).2 = cylInf (lg z).1 (lg z).2 * (y / z) := by
        have e3 : (L y).1 = (lg z).1 + (Complex.log (y / z)).re / (2 * Real.pi) := by
          simp only [L, Prod.fst_add]; congr 1
          change (Complex.log (y / z) / (2 * Real.pi)).re = _
          rw [show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
        have e4 : (L y).2 = (lg z).2 + (Complex.log (y / z)).im / (2 * Real.pi) := by
          simp only [L, Prod.snd_add]; congr 1
          change (Complex.log (y / z) / (2 * Real.pi)).im = _
          rw [show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
        have e5 : (Real.exp (2 * Real.pi * ((Complex.log (y / z)).re / (2 * Real.pi))) : ℂ) * cis ((Complex.log (y / z)).im / (2 * Real.pi)) = y / z := by
          have f1 : 2 * Real.pi * ((Complex.log (y / z)).re / (2 * Real.pi)) = (Complex.log (y / z)).re := by field_simp
          have f2 : 2 * Real.pi * ((Complex.log (y / z)).im / (2 * Real.pi)) = (Complex.log (y / z)).im := by field_simp
          rw [cis, f2]
          rw [f1, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, Complex.exp_log e1]
        rw [cylInf_eq, cylInf_eq, e3, e4, cis_add, mul_add, Real.exp_add, Complex.ofReal_mul]
        conv_rhs => rw [← e5]
        ring
      rw [e2, cylInf_lg hz]; field_simp
    change f (lg y) = f (L y)
    conv_lhs => rw [c1]
    exact ob_desc_cyl hp _ _
  have ho : IsOpen (Ioi s₁ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hfL : ContDiffAt ℝ ∞ f (L z) := by rw [hL0]; exact hf.contDiffAt (ho.mem_nhds ⟨hz1, mem_univ _⟩)
  refine ⟨(hfL.comp z hL).congr_of_eventuallyEq hev, fun v => ?_⟩
  have h2 := HasFDerivAt.comp z (hfL.differentiableAt (by simp)).hasFDerivAt (hL.differentiableAt (by simp)).hasFDerivAt
  rw [hev.fderiv_eq]
  have h3 : HasFDerivAt (fun y => f (L y)) _ z := h2
  rw [h3.fderiv, hL0, ContinuousLinearMap.comp_apply, hLd]

/-- tends to `0` in `C¹` on the end -/
private def C1s (f : ℝ × ℝ → F) : Prop := ∀ ε > 0, ∃ s₁ : ℝ, ∀ s t, s₁ ≤ s → ‖f (s, t)‖ ≤ ε ∧ ‖fderiv ℝ f (s, t)‖ ≤ ε

private theorem C1s.of (f : ℝ × ℝ → F) (h : TendstoZeroCInfty f) : C1s f := fun ε hε => by
  obtain ⟨a, ha⟩ := h.2 0 ε hε
  obtain ⟨b, hb⟩ := h.2 1 ε hε
  refine ⟨max a b, fun s t hs => ⟨?_, ?_⟩⟩
  · have := ha s ((le_max_left _ _).trans hs) t; rwa [norm_iteratedFDeriv_zero] at this
  · have := hb s ((le_max_right _ _).trans hs) t
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

private theorem C1s.add {f g : ℝ × ℝ → F} (hf : C1s f) (hg : C1s g) {s₀ : ℝ} (df : ∀ s t, s₀ < s → DifferentiableAt ℝ f (s, t))
    (dg : ∀ s t, s₀ < s → DifferentiableAt ℝ g (s, t)) : C1s fun p => f p + g p := fun ε hε => by
  obtain ⟨a, ha⟩ := hf (ε / 2) (by positivity)
  obtain ⟨b, hb⟩ := hg (ε / 2) (by positivity)
  refine ⟨max (max a b) (s₀ + 1), fun s t hs => ?_⟩
  have h1 := ha s t ((le_max_left _ _).trans ((le_max_left _ _).trans hs))
  have h2 := hb s t ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
  have h3 : s₀ < s := by linarith [(le_max_right (max a b) (s₀ + 1)).trans hs]
  refine ⟨(norm_add_le _ _).trans (by linarith), ?_⟩
  have := fderiv_fun_add (df s t h3) (dg s t h3)
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

/-- Composition of a periodic function vanishing on the zero section with a curve approaching it. -/
private theorem C1s.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × E → F} (hG : ContDiff ℝ ∞ G) (hp : ∀ t k, G (t + 1, k) = G (t, k))
    (h0 : ∀ t, G (t, 0) = 0) {τ : ℝ × ℝ → ℝ} {k : ℝ × ℝ → E} {s₀ B : ℝ} (dτ : ∀ s t, s₀ < s → DifferentiableAt ℝ τ (s, t))
    (bτ : ∀ s t, s₀ < s → ‖fderiv ℝ τ (s, t)‖ ≤ B) (dk : ∀ s t, s₀ < s → DifferentiableAt ℝ k (s, t)) (hk : C1s k) :
    C1s fun p => G (τ p, k p) := by
  have hDc := hG.continuous_fderiv (by simp)
  have Dp : ∀ t k, fderiv ℝ G (t + 1, k) = fderiv ℝ G (t, k) := fun t k => by
    have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := (t, k)) ((1 : ℝ), (0 : E))
    have h6 : (fun q : ℝ × E => G (q + ((1 : ℝ), (0 : E)))) = G := funext fun q => by
      obtain ⟨t, w⟩ := q; simp only [Prod.mk_add_mk, add_zero]; exact hp t w
    rw [h6] at h5
    simp only [Prod.mk_add_mk, add_zero] at h5
    exact h5.symm
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hDc.comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => ((t, 0) : ℝ × E))).continuousOn
  have hB₀' : ∀ t, ‖fderiv ℝ G (t, 0)‖ < |B₀| + 1 := fun t => by
    have h1 := hB₀ (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have h2 : Function.Periodic (fun t => fderiv ℝ G (t, 0)) 1 := fun t => Dp t 0
    have h3 := h2.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one] at h3
    rw [← h3]
    calc _ ≤ B₀ := h1
      _ < _ := by linarith [le_abs_self B₀]
  obtain ⟨c₁, hc₁, h1⟩ := ob_unifE (U := {q | ‖fderiv ℝ G q‖ < |B₀| + 1}) (isOpen_lt hDc.norm continuous_const) hB₀'
    (fun t w => by change ‖fderiv ℝ G (t + 1, w)‖ < _ ↔ ‖fderiv ℝ G (t, w)‖ < _; rw [Dp])
  have hd0 : ∀ t, fderiv ℝ G (t, 0) (1, 0) = 0 := fun t => by
    have a := ob_curve (hG.differentiable (by simp) (t, 0)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : E))) rfl
    simp only [h0] at a
    exact a.unique (hasDerivAt_const t (0 : F))
  intro ε hε
  set B' := |B| + 1
  have hB' : 0 < B' := by positivity
  set B₁ := |B₀| + 1
  have hB₁ : 0 < B₁ := by positivity
  obtain ⟨c₂, hc₂, h2⟩ := ob_unifE (U := {q | ‖fderiv ℝ G q (1, 0)‖ < ε / (2 * B')})
    (isOpen_lt (hDc.clm_apply continuous_const).norm continuous_const) (fun t => by
      change ‖fderiv ℝ G (t, 0) (1, 0)‖ < _; rw [hd0, norm_zero]; positivity)
    (fun t w => by change ‖fderiv ℝ G (t + 1, w) (1, 0)‖ < _ ↔ ‖fderiv ℝ G (t, w) (1, 0)‖ < _; rw [Dp])
  obtain ⟨c₃, hc₃, h3⟩ := ob_unifE (U := {q | ‖G q‖ < ε}) (isOpen_lt hG.continuous.norm continuous_const) (fun t => by
      change ‖G (t, 0)‖ < _; rw [h0, norm_zero]; exact hε) (fun t w => by change ‖G (t + 1, w)‖ < _ ↔ ‖G (t, w)‖ < _; rw [hp])
  set ε' := min (min (c₁ / 2) (c₂ / 2)) (min (c₃ / 2) (ε / (2 * B₁)))
  have hε' : 0 < ε' := by positivity
  obtain ⟨a, ha⟩ := hk ε' hε'
  refine ⟨max a (s₀ + 1), fun s t hs => ?_⟩
  obtain ⟨k1, k2⟩ := ha s t ((le_max_left _ _).trans hs)
  have hs0 : s₀ < s := by linarith [(le_max_right a (s₀ + 1)).trans hs]
  have g1 : ‖k (s, t)‖ < c₁ := by linarith [k1.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have g2 : ‖k (s, t)‖ < c₂ := by linarith [k1.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have g3 : ‖k (s, t)‖ < c₃ := by linarith [k1.trans ((min_le_right _ _).trans (min_le_left _ _))]
  refine ⟨le_of_lt (h3 (τ (s, t)) _ g3), ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_⟩
  have d1 := (dτ s t hs0).hasFDerivAt.prodMk (dk s t hs0).hasFDerivAt
  have d2 : HasFDerivAt (fun p => G (τ p, k p)) _ (s, t) := HasFDerivAt.comp (s, t) (f := fun p => (τ p, k p)) (hG.differentiable (by simp) (τ (s, t), k (s, t))).hasFDerivAt d1
  rw [d2.fderiv]
  change ‖fderiv ℝ G (τ (s, t), k (s, t)) (fderiv ℝ τ (s, t) v, fderiv ℝ k (s, t) v)‖ ≤ _
  have e : ((fderiv ℝ τ (s, t) v, fderiv ℝ k (s, t) v) : ℝ × E) = (fderiv ℝ τ (s, t) v) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), fderiv ℝ k (s, t) v) := by simp
  rw [e, map_add, map_smul]
  have b1 : ‖(fderiv ℝ τ (s, t) v) • fderiv ℝ G (τ (s, t), k (s, t)) (1, 0)‖ ≤ (B' * ‖v‖) * (ε / (2 * B')) := by
    rw [norm_smul]
    refine mul_le_mul (((fderiv ℝ τ (s, t)).le_opNorm v).trans ?_) (le_of_lt (h2 _ _ g2)) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right ((bτ s t hs0).trans (by linarith [le_abs_self B])) (norm_nonneg _)
  have b2 : ‖fderiv ℝ G (τ (s, t), k (s, t)) (0, fderiv ℝ k (s, t) v)‖ ≤ B₁ * (ε / (2 * B₁) * ‖v‖) := by
    refine ((fderiv ℝ G (τ (s, t), k (s, t))).le_opNorm _).trans (mul_le_mul (le_of_lt (h1 _ _ g1)) ?_ (norm_nonneg _) hB₁.le)
    have : ‖((0 : ℝ), fderiv ℝ k (s, t) v)‖ = ‖fderiv ℝ k (s, t) v‖ := by simp [Prod.norm_def]
    rw [this]
    exact ((fderiv ℝ k (s, t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (k2.trans ((min_le_right _ _).trans (min_le_right _ _))) (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  field_simp
  ring

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
section gen
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
private theorem C1s.clm {f : ℝ × ℝ → F} (hf : C1s f) (L : F →L[ℝ] G) {s₀ : ℝ} (df : ∀ s t, s₀ < s → DifferentiableAt ℝ f (s, t)) :
    C1s fun p => L (f p) := fun ε hε => by
  obtain ⟨a, ha⟩ := hf (ε / (‖L‖ + 1)) (by positivity)
  refine ⟨max a (s₀ + 1), fun s t hs => ?_⟩
  obtain ⟨h1, h2⟩ := ha s t ((le_max_left _ _).trans hs)
  have h3 : s₀ < s := by linarith [(le_max_right a (s₀ + 1)).trans hs]
  have h4 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg L]
  have h5 : HasFDerivAt (fun p => L (f p)) (L.comp (fderiv ℝ f (s, t))) (s, t) := HasFDerivAt.comp (s, t) (g := L) L.hasFDerivAt (df s t h3).hasFDerivAt
  refine ⟨((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans h4, ?_⟩
  rw [h5.fderiv]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans h4

private theorem C1s.prodMk {f : ℝ × ℝ → F} {g : ℝ × ℝ → G} (hf : C1s f) (hg : C1s g) {s₀ : ℝ} (df : ∀ s t, s₀ < s → DifferentiableAt ℝ f (s, t))
    (dg : ∀ s t, s₀ < s → DifferentiableAt ℝ g (s, t)) : C1s fun p => (f p, g p) := fun ε hε => by
  obtain ⟨a, ha⟩ := hf ε hε
  obtain ⟨b, hb⟩ := hg ε hε
  refine ⟨max (max a b) (s₀ + 1), fun s t hs => ?_⟩
  have h1 := ha s t ((le_max_left _ _).trans ((le_max_left _ _).trans hs))
  have h2 := hb s t ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
  have h3 : s₀ < s := by linarith [(le_max_right (max a b) (s₀ + 1)).trans hs]
  refine ⟨max_le h1.1 h2.1, ?_⟩
  rw [((df s t h3).hasFDerivAt.prodMk (dg s t h3).hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => max_le ?_ ?_
  · exact ((fderiv ℝ f (s, t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1.2 (norm_nonneg _))
  · exact ((fderiv ℝ g (s, t)).le_opNorm v).trans (mul_le_mul_of_nonneg_right h2.2 (norm_nonneg _))

private theorem C1s.exp {μ : ℝ} (hμ : μ < 0) : C1s fun p : ℝ × ℝ => Real.exp (μ * p.1) := fun ε hε => by
  have h1 : Tendsto (fun s : ℝ => Real.exp (μ * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hμ)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by positivity : 0 < ε / (|μ| + 1))))
  refine ⟨a, fun s t hs => ?_⟩
  have h2 := ha s hs
  have h3 : |μ| * (ε / (|μ| + 1)) ≤ ε := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg μ]
  have h4 : ε / (|μ| + 1) ≤ ε := div_le_self hε.le (by linarith [abs_nonneg μ])
  refine ⟨by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h2.le.trans h4, ?_⟩
  have h5 : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (μ * p.1)) (Real.exp (μ * s) • μ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).const_mul μ |>.exp
  rw [h5.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h6 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  calc Real.exp (μ * s) * (|μ| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) ≤ (ε / (|μ| + 1)) * (|μ| * 1) := by gcongr
    _ ≤ ε := by rw [mul_one, mul_comm]; exact h3
end gen
variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1} {Tb : ℝ × ℂ → V 1} {c : ℝ}
/-- the coordinate of a vector in the frame -/
private noncomputable def cd (a b : ℝ → V 1) (q : ℝ × V 1) : ℂ :=
  ((omegaL q.2 (b q.1) / omegaL (a q.1) (b q.1) : ℝ) : ℂ) + ((omegaL (a q.1) q.2 / omegaL (a q.1) (b q.1) : ℝ) : ℂ) * Complex.I

private theorem cd_smooth (hf : Fr P a b) : ContDiff ℝ ∞ (cd a b) := by
  have h0 : ∀ q : ℝ × V 1, omegaL (a q.1) (b q.1) ≠ 0 := fun q => by rw [omegaL_apply]; exact (hf.pos _).ne'
  have ha := hf.sa.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := V 1) (n := ∞))
  have hb := hf.sb.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := V 1) (n := ∞))
  have e1 := (omegaL.contDiff.comp ha).clm_apply hb
  exact (Complex.ofRealCLM.contDiff.comp (((omegaL.contDiff.comp contDiff_snd).clm_apply hb).div e1 h0)).add
    ((Complex.ofRealCLM.contDiff.comp (((omegaL.contDiff.comp ha).clm_apply contDiff_snd).div e1 h0)).mul contDiff_const)

private theorem cd_zero (t : ℝ) : cd a b (t, 0) = 0 := by simp [cd]

private theorem cd_Nt (hf : Fr P a b) (t : ℝ) (w : ℂ) : cd a b (t, Nt a b t w) = w := by
  have h0 := (hf.pos t).ne'
  simp only [cd, omegaL_apply, Nt, ka_om_add_left, ka_om_add_right, ka_om_smul_left, ka_om_smul_right, ka_om_self, mul_zero, add_zero, zero_add,
    mul_div_cancel_right₀ _ h0]
  exact Complex.re_add_im w

private theorem Nt_cd (hH : IsStrictlyStarShapedLevel H) (h : Tube P a b Tb c) (hf : Fr P a b) {t : ℝ} {n : V 1} (hn : IsInXi H (P.x (P.T * t)) n) :
    Nt a b t (cd a b (t, n)) = n := by
  have hcp := h.cpos
  obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 hH (by simp) h.sm h.lev (h.dinj t 0 (by rw [norm_zero]; exact hcp))
  have h1 := ob_range hH (h.sm.differentiable (by simp)) (h.lev (t, 0)) (v := n) (by rw [h.zer]; exact hn.2) (hπ.self_of_nhds.differentiableAt (by simp)) π1
  rw [π0, ← Prod.mk.eta (p := fderiv ℝ π (Tb (t, 0)) n), h.D0] at h1
  set r := (fderiv ℝ π (Tb (t, 0)) n).1
  set w := (fderiv ℝ π (Tb (t, 0)) n).2
  have h2 := congrArg (liouvilleCLM (P.x (P.T * t))) h1
  rw [map_add, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, (Nt_xi hf t w).1, (ka_reeb_spec H hH _ (P.mem _)).2.1, hn.1, smul_eq_mul,
    mul_one, add_zero] at h2
  rw [h2, zero_smul, zero_add] at h1
  rw [← h1, cd_Nt hf]

/-- the flow to `x = 0` -/
private noncomputable def Pj (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := φ (-σ p) p

section Pjs
variable {Φ : ℝ → V 1 → V 1} {φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {σ : ℝ × ℝ × ℝ → ℝ} (h : BU Φ Tb φ σ)
include h
private theorem Pj_smooth : ContDiff ℝ ∞ (Pj φ σ) := h.sm.comp (h.ssm.neg.prodMk contDiff_id)

private theorem Pj_x (p : ℝ × ℝ × ℝ) : (Pj φ σ p).2.1 = 0 := (h.s0 _).1 (by rw [Pj, h.sfl]; ring)

private theorem Pj_id {p : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) : Pj φ σ p = p := by rw [Pj, (h.s0 p).2 hp, neg_zero, h.zero]

private theorem Pj_r0 (t x : ℝ) : (Pj φ σ (t, x, 0)).2.2 = 0 := h.r0 _ _ _

private theorem Pj_per (t x r : ℝ) : Pj φ σ (t + 1, x, r) = ((Pj φ σ (t, x, r)).1 + 1, (Pj φ σ (t, x, r)).2.1, (Pj φ σ (t, x, r)).2.2) := by
  have := h.eqv (-σ (t, x, r)) t x r 1 0
  simp only [Int.cast_one, Int.cast_zero, add_zero] at this
  rw [Pj, h.sper, this]; rfl

/-- the factor `r'' / r` -/
private theorem Pj_l : ∃ l : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ p, (Pj φ σ p).2.2 = l p * p.2.2) ∧ (∀ t r, l (t, 0, r) = 1) ∧ ∀ t x r, l (t + 1, x, r) = l (t, x, r) := by
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q => (Pj φ σ (q.1.1, q.1.2, q.2)).2.2
  have hg : ContDiff ℝ ∞ g := contDiff_snd.comp (contDiff_snd.comp ((Pj_smooth h).comp
    ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))))
  obtain ⟨M1, M2⟩ := hadamard_integral_fderiv g hg
  refine ⟨fun p => (∫ θ in (0 : ℝ)..1, fderiv ℝ (fun a => g ((p.1, p.2.1), a)) (θ • p.2.2)) 1, ?_, fun p => ?_, fun t r => ?_, fun t x r => ?_⟩
  · exact (M1.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))).clm_apply contDiff_const
  · have h1 := M2 ((p.1, p.2.1), p.2.2)
    have h2 : g ((p.1, p.2.1), 0) = 0 := Pj_r0 h _ _
    rw [h2, zero_add] at h1
    change g ((p.1, p.2.1), p.2.2) = _
    rw [h1]
    set L := ∫ θ in (0 : ℝ)..1, fderiv ℝ (fun a => g ((p.1, p.2.1), a)) (θ • p.2.2)
    have : L p.2.2 = L (p.2.2 • (1 : ℝ)) := by simp
    change L p.2.2 = _
    rw [this, map_smul, smul_eq_mul, mul_comm]
  · have h1 : (fun a => g ((t, 0), a)) = id := funext fun a => by
      have := Pj_id h (p := (t, 0, a)) rfl
      simp only [g, this, id]
    simp only [h1, fderiv_id]
    simp
  · have h1 : (fun a => g ((t + 1, x), a)) = fun a => g ((t, x), a) := funext fun a => by simp only [g, Pj_per h]
    simp only [h1]
end Pjs
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
private theorem exists_Lg : ∃ L : ℂ → ℂ, ContDiff ℝ ∞ L ∧ L 1 = 0 ∧ ∀ w, ‖w - 1‖ < 1 / 4 → L w = Complex.log w := by
  let β : ContDiffBump (1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have h1 : ∀ w, ‖w - 1‖ < 1 / 4 → (β w : ℂ) * Complex.log w = Complex.log w := fun w hw => by
    rw [β.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hw.le), Complex.ofReal_one, one_mul]
  refine ⟨fun w => (β w : ℂ) * Complex.log w, ?_, by simp, h1⟩
  rw [contDiff_iff_contDiffAt]; intro w
  rcases lt_or_ge ‖w - 1‖ 1 with hw | hw
  · have h2 : w ∈ Complex.slitPlane := by
      left
      have := (Complex.abs_re_le_norm (w - 1)).trans_lt hw
      rw [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_lt.1 this).1]
    exact (Complex.ofRealCLM.contDiff.comp β.contDiff).contDiffAt.mul ((Complex.contDiffAt_log h2).restrict_scalars ℝ)
  · have h3 : ∀ᶠ y in 𝓝 w, ‖y - 1‖ > 1 / 2 := (by fun_prop : ContinuousAt (fun y : ℂ => ‖y - 1‖) w).eventually (lt_mem_nhds (by linarith))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h3] with y hy
    rw [β.zero_of_le_dist (by rw [dist_eq_norm]; exact hy.le), Complex.ofReal_zero, zero_mul]

private theorem cd_add (a b : ℝ → V 1) (t : ℝ) (m n : V 1) : cd a b (t, m + n) = cd a b (t, m) + cd a b (t, n) := by
  simp only [cd, omegaL_apply, ka_om_add_left, ka_om_add_right, add_div]; push_cast; ring

private theorem cd_smul (a b : ℝ → V 1) (t r : ℝ) (m : V 1) : cd a b (t, r • m) = (r : ℂ) * cd a b (t, m) := by
  simp only [cd, omegaL_apply, ka_om_smul_left, ka_om_smul_right, mul_div_assoc]; push_cast; ring

variable {H : V 1 → ℝ} {P : ReebOrbit H} {Tb : ℝ × ℂ → V 1} {c : ℝ}
/-- the end of a curve in angular coordinates -/
private structure EN (Tb : ℝ × ℂ → V 1) (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ) (w : ℝ × ℝ → V 1) (μ c₀ S : ℝ)
    (p : ℝ × ℝ → ℝ × ℝ × ℝ) (δ : ℝ × ℝ → ℝ × ℝ) : Prop where
  psm : ContDiffOn ℝ ∞ p (Ioi S ×ˢ univ)
  dsm : ContDiffOn ℝ ∞ δ (Ioi S ×ˢ univ)
  pper : ∀ s t, S < s → p (s, t + 1) = ((p (s, t)).1 + 1, (p (s, t)).2)
  dper : ∀ s t, S < s → δ (s, t + 1) = δ (s, t)
  eq : ∀ s t, S < s → w (s, t) = Tb (pw (p (s, t)))
  rpos : ∀ s t, S < s → 0 < (p (s, t)).2.2
  pj : ∀ s t, S < s → Pj φ σ (p (s, t)) = (t + c₀ + (δ (s, t)).2, 0, Real.exp (μ * (s + (δ (s, t)).1)))
  small : C1s fun q => (p q).2
  dc : C1s δ

private theorem exists_EN (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J)
    {u : ℂ → V 1} {μ : ℝ} {v : ℝ → V 1} (hv : HasAsymptoticEigenvector H J u cylInf P 1 μ v)
    (h : Tube P v (fun t => J (P.x (P.T * t)) (v t)) Tb c) {Φ : ℝ → V 1 → V 1} {φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {σ : ℝ × ℝ × ℝ → ℝ}
    (B : BU Φ Tb φ σ) : ∃ c₀ S p δ, EN Tb φ σ (endW H u cylInf) μ c₀ S p δ := by
  have hT := P.T_pos
  obtain ⟨hf, -⟩ := ob_eig hH hJ hv.1
  set b : ℝ → V 1 := fun t => J (P.x (P.T * t)) (v t) with hb
  obtain ⟨-, hμ, c₁, τ, r, s₀, hτ, hr, hend⟩ := hv
  rw [one_mul] at hμ
  simp only [one_mul] at hτ hend
  obtain ⟨sτ, hτs⟩ := hτ.1
  obtain ⟨sr, hrs⟩ := hr.1
  have hc := h.cpos
  set c₀ := c₁ / P.T
  let e1 : ℝ × ℝ → ℝ := fun p => τ p - P.T * p.2 - c₁
  let θ : ℝ × ℝ → ℝ := fun p => τ p / P.T
  have hθ : ∀ p, θ p = p.2 + c₀ + (1 / P.T) * e1 p := fun p => by simp only [θ, e1, c₀]; field_simp; ring
  set S₀ := max (max sτ sr) s₀ with hS₀
  have ho : IsOpen (Ioi S₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have mem : ∀ {s t : ℝ}, S₀ < s → Ioi S₀ ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) := fun hs => ho.mem_nhds ⟨hs, mem_univ _⟩
  have he1 : ContDiffOn ℝ ∞ e1 (Ioi S₀ ×ˢ univ) := hτs.mono (prod_mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _))) subset_rfl)
  have hrr : ContDiffOn ℝ ∞ r (Ioi S₀ ×ˢ univ) := hrs.mono (prod_mono (Ioi_subset_Ioi ((le_max_right _ _).trans (le_max_left _ _))) subset_rfl)
  have hθs : ContDiffOn ℝ ∞ θ (Ioi S₀ ×ˢ univ) :=
    ((contDiff_snd.add contDiff_const).contDiffOn.add (contDiffOn_const.mul he1)).congr fun p _ => hθ p
  have D : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Ioi S₀ ×ˢ univ) →
      ∀ s t, S₀ < s → DifferentiableAt ℝ f (s, t) := fun hf s t hs => (hf.contDiffAt (mem hs)).differentiableAt (by simp)
  have ce1 : C1s e1 := C1s.of e1 hτ
  have cr : C1s r := C1s.of r hr
  let e2 : ℝ × ℝ → ℝ := fun p => (1 / P.T) * e1 p
  have ce2 : C1s e2 := C1s.clm ce1 ((1 / P.T) • ContinuousLinearMap.id ℝ ℝ) (D he1)
  have he2 : ContDiffOn ℝ ∞ e2 (Ioi S₀ ×ˢ univ) := contDiffOn_const.mul he1
  -- derivative bound of `θ`
  obtain ⟨S₁, hS₁⟩ := ce2 1 one_pos
  set S₂ := max S₀ S₁
  have h02 : S₀ ≤ S₂ := le_max_left _ _
  have bθ : ∀ s t, S₂ < s → ‖fderiv ℝ θ (s, t)‖ ≤ 2 := fun s t hs => by
    have h1 : HasFDerivAt θ (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ e2 (s, t)) (s, t) := by
      have a1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).add_const c₀).add (D he2 s t (h02.trans_lt hs)).hasFDerivAt
      exact a1.congr_of_eventuallyEq (Eventually.of_forall hθ)
    rw [h1.fderiv]
    refine (norm_add_le _ _).trans ?_
    have a2 := (hS₁ s t ((le_max_right _ _).trans hs.le)).2
    have a3 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
    linarith
  have D2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}, ContDiffOn ℝ ∞ f (Ioi S₀ ×ˢ univ) →
      ∀ s t, S₂ < s → DifferentiableAt ℝ f (s, t) := fun hf s t hs => D hf s t (h02.trans_lt hs)
  obtain ⟨L, hL, L1, L2⟩ := exists_Lg
  have cdp : ∀ t k, cd v b (t + 1, k) = cd v b (t, k) := fun t k => by simp only [cd, hf.pa, hf.pb]
  let ρ : ℝ × ℝ → ℂ := fun p => cd v b (θ p, r p)
  have hρ : ContDiffOn ℝ ∞ ρ (Ioi S₀ ×ˢ univ) := (cd_smooth hf).comp_contDiffOn (hθs.prodMk hrr)
  have cρ : C1s ρ := C1s.comp (cd_smooth hf) cdp cd_zero (D2 hθs) bθ (D2 hrr) cr
  let Λ : ℝ × ℝ → ℂ := fun p => L (1 + ρ p)
  have hΛ : ContDiffOn ℝ ∞ Λ (Ioi S₀ ×ˢ univ) := hL.comp_contDiffOn (contDiffOn_const.add hρ)
  have cΛ : C1s Λ := C1s.comp (G := fun q : ℝ × ℂ => L (1 + q.2)) (hL.comp (contDiff_const.add contDiff_snd)) (fun _ _ => rfl)
    (fun t => by simp only [add_zero, L1]) (D2 hθs) bθ (D2 hρ) cρ
  let x' : ℝ × ℝ → ℝ := fun p => (1 / (2 * Real.pi)) * (Λ p).im
  have hx' : ContDiffOn ℝ ∞ x' (Ioi S₀ ×ˢ univ) := contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn hΛ)
  have cx' : C1s x' := C1s.clm cΛ ((1 / (2 * Real.pi)) • Complex.imCLM) (D2 hΛ)
  let l' : ℝ × ℝ → ℝ := fun p => (Λ p).re
  have hl' : ContDiffOn ℝ ∞ l' (Ioi S₀ ×ˢ univ) := Complex.reCLM.contDiff.comp_contDiffOn hΛ
  have cl' : C1s l' := C1s.clm cΛ Complex.reCLM (D2 hΛ)
  let r' : ℝ × ℝ → ℝ := fun p => Real.exp (μ * p.1) * Real.exp (l' p)
  have hex : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.exp (μ * p.1)) (Ioi S₀ ×ˢ univ) := (contDiff_const.mul contDiff_fst).exp.contDiffOn
  have hr' : ContDiffOn ℝ ∞ r' (Ioi S₀ ×ˢ univ) := hex.mul hl'.exp
  have cr' : C1s r' := C1s.comp (E := ℝ × ℝ) (G := fun q : ℝ × ℝ × ℝ => q.2.1 * Real.exp q.2.2)
    ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd).exp) (fun _ _ => rfl) (fun t => by simp) (D2 hθs) bθ
    (D2 (hex.prodMk hl')) (C1s.prodMk (C1s.exp hμ) cl' (D2 hex) (D2 hl'))
  have hq : ContDiffOn ℝ ∞ (fun p => (x' p, r' p)) (Ioi S₀ ×ˢ univ) := hx'.prodMk hr'
  have cq : C1s fun p => (x' p, r' p) := C1s.prodMk cx' cr' (D2 hx') (D2 hr')
  obtain ⟨l, hl, l1, l2, l3⟩ := Pj_l B
  let G2 : ℝ × ℝ × ℝ → ℝ := fun q => (1 / μ) * (L (l q)).re
  have hG2 : ContDiff ℝ ∞ G2 := contDiff_const.mul (Complex.reCLM.contDiff.comp (hL.comp (Complex.ofRealCLM.contDiff.comp hl)))
  have c2 : C1s fun p => G2 (θ p, x' p, r' p) := C1s.comp (E := ℝ × ℝ) hG2 (fun t k => by simp only [G2]; rw [show ((t + 1, k) : ℝ × ℝ × ℝ) = (t + 1, k.1, k.2) from rfl, l3])
    (fun t => by simp only [G2]; rw [show ((t, 0) : ℝ × ℝ × ℝ) = (t, 0, 0) from rfl, l2, Complex.ofReal_one, L1, Complex.zero_re, mul_zero]) (D2 hθs) bθ (D2 hq) cq
  let G3 : ℝ × ℝ × ℝ → ℝ := fun q => (Pj φ σ q).1 - q.1
  have hG3 : ContDiff ℝ ∞ G3 := (contDiff_fst.comp (Pj_smooth B)).sub contDiff_fst
  have c3 : C1s fun p => G3 (θ p, x' p, r' p) := C1s.comp (E := ℝ × ℝ) hG3 (fun t k => by
      simp only [G3]; rw [show ((t + 1, k) : ℝ × ℝ × ℝ) = (t + 1, k.1, k.2) from rfl, Pj_per B]; simp)
    (fun t => by simp only [G3]; rw [Pj_id B rfl]; simp) (D2 hθs) bθ (D2 hq) cq
  have hq3 : ContDiffOn ℝ ∞ (fun p => (θ p, x' p, r' p)) (Ioi S₀ ×ˢ univ) := hθs.prodMk hq
  have h2 : ContDiffOn ℝ ∞ (fun p => G2 (θ p, x' p, r' p)) (Ioi S₀ ×ˢ univ) := hG2.comp_contDiffOn hq3
  have h3 : ContDiffOn ℝ ∞ (fun p => G3 (θ p, x' p, r' p)) (Ioi S₀ ×ˢ univ) := hG3.comp_contDiffOn hq3
  have hl2 : ContDiffOn ℝ ∞ (fun p => (1 / μ) * l' p) (Ioi S₀ ×ˢ univ) := contDiffOn_const.mul hl'
  have cl2 : C1s fun p => (1 / μ) * l' p := C1s.clm cl' ((1 / μ) • ContinuousLinearMap.id ℝ ℝ) (D2 hl')
  let δ : ℝ × ℝ → ℝ × ℝ := fun p => ((1 / μ) * l' p + G2 (θ p, x' p, r' p), G3 (θ p, x' p, r' p) + e2 p)
  have hδ : ContDiffOn ℝ ∞ δ (Ioi S₀ ×ˢ univ) := (hl2.add h2).prodMk (h3.add he2)
  have cδ : C1s δ := C1s.prodMk (C1s.add cl2 c2 (D2 hl2) (D2 h2)) (C1s.add c3 ce2 (D2 h3) (D2 he2)) (D2 (hl2.add h2)) (D2 (h3.add he2))
  -- thresholds
  obtain ⟨a₁, ha₁⟩ := cρ (1 / 8) (by norm_num)
  obtain ⟨a₂, ha₂⟩ := cr' (c / 2) (by positivity)
  obtain ⟨a₃, ha₃⟩ := ce2 (1 / 4) (by norm_num)
  have cl1 : C1s fun p => l (θ p, x' p, r' p) - 1 := C1s.comp (E := ℝ × ℝ) (G := fun q : ℝ × ℝ × ℝ => l q - 1) (hl.sub contDiff_const)
    (fun t k => by rw [show ((t + 1, k) : ℝ × ℝ × ℝ) = (t + 1, k.1, k.2) from rfl, l3])
    (fun t => by rw [show ((t, 0) : ℝ × ℝ × ℝ) = (t, 0, 0) from rfl, l2, sub_self]) (D2 hθs) bθ (D2 hq) cq
  obtain ⟨a₄, ha₄⟩ := cl1 (1 / 8) (by norm_num)
  set S := max S₂ (max (max a₁ a₂) (max a₃ a₄))
  have q0 : S₀ ≤ S := h02.trans (le_max_left _ _)
  have q1 : a₁ ≤ S := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have q2 : a₂ ≤ S := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have q3 : a₃ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have q4 : a₄ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have rp : ∀ p, 0 < r' p := fun p => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  -- the coordinate
  have hk : ∀ s t, S < s → (r' (s, t) : ℂ) * cis (x' (s, t)) = (Real.exp (μ * s) : ℂ) * (1 + ρ (s, t)) := fun s t hs => by
    have b1 := (ha₁ s t (q1.trans hs.le)).1
    have b2 : Λ (s, t) = Complex.log (1 + ρ (s, t)) := L2 _ (by rw [add_sub_cancel_left]; linarith)
    have b3 : 1 + ρ (s, t) ≠ 0 := fun h0 => by
      have : ρ (s, t) = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at b1; linarith
    have b4 : cis (x' (s, t)) = Complex.exp ((Λ (s, t)).im * Complex.I) := by
      simp only [cis, x']; congr 3; field_simp
    have b5 : (Real.exp (l' (s, t)) : ℂ) * cis (x' (s, t)) = 1 + ρ (s, t) := by
      rw [b4, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, b2, Complex.exp_log b3]
    simp only [r', Complex.ofReal_mul]
    rw [mul_assoc, b5]
  have hθT : ∀ p, P.T * θ p = τ p := fun p => by simp only [θ]; field_simp
  have heq : ∀ s t, S < s → endW H u cylInf (s, t) = Tb (pw (θ (s, t), x' (s, t), r' (s, t))) := fun s t hs => by
    obtain ⟨g1, g2⟩ := hend s (((le_max_right _ _).trans q0).trans hs.le) t
    have n1 : ‖(pw (θ (s, t), x' (s, t), r' (s, t))).2‖ < c := by
      rw [pw_norm]; have := (ha₂ s t (q2.trans hs.le)).1; rw [Real.norm_eq_abs] at this; simp only; linarith
    rw [show pw (θ (s, t), x' (s, t), r' (s, t)) = (θ (s, t), (pw (θ (s, t), x' (s, t), r' (s, t))).2) from rfl, h.eq _ _ n1, g2]
    simp only [pw]
    rw [hk s t hs, hθT]
    congr 2
    rw [← hθT, mul_div_cancel_left₀ _ hT.ne'] at g1
    change _ • (v (θ (s, t)) + r (s, t)) = _
    conv_lhs => rw [← Nt_cd hH h hf g1]
    congr 1
    rw [cd_smul, cd_add]
    congr 2
    have := cd_Nt hf (θ (s, t)) 1
    simp only [Nt, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero] at this
    exact this
  have hper : ∀ s t, S < s → θ (s, t + 1) = θ (s, t) + 1 ∧ ρ (s, t + 1) = ρ (s, t) := fun s t hs => by
    have w1 : endW H u cylInf (s, t + 1) = endW H u cylInf (s, t) := by
      have : cylInf s (t + 1) = cylInf s t := by rw [cylInf_eq, cylInf_eq, cis_add, cis_one, mul_one]
      simp only [endW, this]
    rw [heq _ _ hs, heq _ _ hs] at w1
    have nn : ∀ t, ‖(pw (θ (s, t), x' (s, t), r' (s, t))).2‖ < c := fun t => by
      rw [pw_norm]; have := (ha₂ s t (q2.trans hs.le)).1; rw [Real.norm_eq_abs] at this; simp only; linarith
    obtain ⟨w2, n, w3⟩ := h.inj _ _ _ _ (nn _) (nn _) w1
    have w4 : θ (s, t) = θ (s, t + 1) + n := w3
    have w5 : (r' (s, t + 1) : ℂ) * cis (x' (s, t + 1)) = (r' (s, t) : ℂ) * cis (x' (s, t)) := w2
    rw [hk _ _ hs, hk _ _ hs] at w5
    have w6 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') w5
    have z1 := (ha₃ s t (q3.trans hs.le)).1
    have z2 := (ha₃ s (t + 1) (q3.trans hs.le)).1
    rw [Real.norm_eq_abs] at z1 z2
    have z3 := hθ (s, t); have z4 := hθ (s, t + 1)
    change θ (s, t) = t + c₀ + e2 (s, t) at z3
    change θ (s, t + 1) = t + 1 + c₀ + e2 (s, t + 1) at z4
    have z5 : |(n : ℝ) + 1| < 1 := by
      have : (n : ℝ) + 1 = e2 (s, t) - e2 (s, t + 1) := by linarith
      rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
    have z6 : n + 1 = 0 := by
      have : |n + 1| < 1 := by exact_mod_cast z5
      exact Int.abs_lt_one_iff.1 this
    have z8 : n = -1 := by omega
    have z7 : (n : ℝ) = -1 := by rw [z8]; norm_num
    exact ⟨by rw [w4, z7]; ring, add_left_cancel w6⟩
  have pp : ∀ s t, S < s → (θ (s, t + 1), x' (s, t + 1), r' (s, t + 1)) = (θ (s, t) + 1, x' (s, t), r' (s, t)) := fun s t hs => by
    obtain ⟨w1, w2⟩ := hper s t hs
    simp only [x', r', l', Λ, w1, w2]
  refine ⟨c₀, S, fun p => (θ p, x' p, r' p), δ, hq3.mono (prod_mono (Ioi_subset_Ioi q0) subset_rfl), hδ.mono (prod_mono (Ioi_subset_Ioi q0) subset_rfl),
    pp, fun s t hs => ?_, heq, fun s t _ => rp _, fun s t hs => ?_, cq, cδ⟩
  · obtain ⟨w1, w2⟩ := hper s t hs
    have w3 : l' (s, t + 1) = l' (s, t) := by simp only [l', Λ, w2]
    have w4 : e2 (s, t + 1) = e2 (s, t) := by
      have z3 := hθ (s, t); have z4 := hθ (s, t + 1)
      change θ (s, t) = t + c₀ + e2 (s, t) at z3
      change θ (s, t + 1) = t + 1 + c₀ + e2 (s, t + 1) at z4
      linarith
    simp only [δ]
    rw [pp s t hs, w3, w4]
    congr 2
    · simp only [G2, l3]
    · simp only [G3, Pj_per B]; ring
  · set q : ℝ × ℝ × ℝ := (θ (s, t), x' (s, t), r' (s, t)) with hqd
    have b1 := (ha₄ s t (q4.trans hs.le)).1
    change ‖l q - 1‖ ≤ 1 / 8 at b1
    rw [Real.norm_eq_abs] at b1
    have b2 : 0 < l q := by linarith [(abs_le.1 b1).1]
    have b3 : L (l q) = ((Real.log (l q) : ℝ) : ℂ) := by
      rw [L2 _ (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith), Complex.ofReal_log b2.le]
    refine Prod.ext ?_ (Prod.ext (Pj_x B q) ?_)
    · change (Pj φ σ q).1 = t + c₀ + ((Pj φ σ q).1 - θ (s, t) + e2 (s, t))
      have z3 : θ (s, t) = t + c₀ + e2 (s, t) := hθ (s, t)
      linarith
    · change (Pj φ σ q).2.2 = Real.exp (μ * (s + ((1 / μ) * l' (s, t) + (1 / μ) * (L (l q)).re)))
      rw [l1, b3, Complex.ofReal_re]
      have : μ * (s + ((1 / μ) * l' (s, t) + (1 / μ) * Real.log (l q))) = Real.log (l q) + (μ * s + l' (s, t)) := by field_simp [hμ.ne]; ring
      rw [this, Real.exp_add, Real.exp_add, Real.exp_log b2]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
private theorem mem_end {S s t : ℝ} (h : S < s) : Ioi S ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, t) :=
  (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h, mem_univ _⟩

section cut
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- cut off a function on the end -/
private noncomputable def cutf (S₁ : ℝ) (f : ℝ × ℝ → F) (p : ℝ × ℝ) : F := Real.smoothTransition (p.1 - S₁) • f p

private theorem cutf_zero {S₁ : ℝ} (f : ℝ × ℝ → F) {p : ℝ × ℝ} (hp : p.1 ≤ S₁) : cutf S₁ f p = 0 := by
  rw [cutf, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

private theorem cutf_one {S₁ : ℝ} (f : ℝ × ℝ → F) {p : ℝ × ℝ} (hp : S₁ + 1 ≤ p.1) : cutf S₁ f p = f p := by
  rw [cutf, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

private theorem cutf_norm (S₁ : ℝ) (f : ℝ × ℝ → F) (p : ℝ × ℝ) : ‖cutf S₁ f p‖ ≤ ‖f p‖ := by
  rw [cutf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

private theorem cutf_smooth {S S₁ : ℝ} (hS : S < S₁) {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Ioi S ×ˢ univ)) : ContDiff ℝ ∞ (cutf S₁ f) := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [contDiff_iff_contDiffAt]; intro p
  rcases lt_or_ge S p.1 with hp | hp
  · exact (hχ.comp (contDiff_fst.sub contDiff_const)).contDiffAt.smul (hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.tendsto p).eventually (gt_mem_nhds (hp.trans_lt hS))] with q hq
    exact cutf_zero f (le_of_lt hq)

private theorem cutf_per {S S₁ : ℝ} (hS : S < S₁) {f : ℝ × ℝ → F} (hf : ∀ s t, S < s → f (s, t + 1) = f (s, t)) (s t : ℝ) :
    cutf S₁ f (s, t + 1) = cutf S₁ f (s, t) := by
  rcases lt_or_ge S s with hp | hp
  · simp only [cutf, hf s t hp]
  · rw [cutf_zero f (by simp only; linarith), cutf_zero f (by simp only; linarith)]

private theorem lg_neg {S₁ : ℝ} (h1 : 0 < S₁) : ∀ᶠ z in 𝓝 (0 : ℂ), (lg z).1 < S₁ := by
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [mem_ball_zero_iff] at hz
  refine lt_of_le_of_lt ?_ h1
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) hz.le) (by positivity)

private theorem cutf_desc {S S₁ : ℝ} (hS : S < S₁) (h1 : 0 < S₁) {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Ioi S ×ˢ univ))
    (hp : ∀ s t, S < s → f (s, t + 1) = f (s, t)) : ContDiff ℝ ∞ fun z => cutf S₁ f (lg z) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [lg_neg h1] with z hz
    exact cutf_zero f hz.le
  · exact (ob_desc (s₁ := (lg z).1 - 1) (cutf_smooth hS hf).contDiffOn (cutf_per hS hp) hz (by linarith)).1
end cut
private theorem cutf_C1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Ioi S ×ˢ univ))
    (hc : C1s f) {ε : ℝ} (hε : 0 < ε) : ∃ S₁, S < S₁ ∧ 0 < S₁ ∧ ∀ p, ‖cutf S₁ f p‖ ≤ ε ∧ ‖fderiv ℝ (cutf S₁ f) p‖ ≤ ε := by
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hχ.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hM' : ∀ x, 0 ≤ x → |deriv Real.smoothTransition x| ≤ M := fun x hx => by
    rcases le_or_gt x 1 with h1 | h1
    · exact hM x ⟨hx, h1⟩
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h1] with y hy using Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const, abs_zero]; exact hM0
  obtain ⟨a, ha⟩ := hc (ε / (M + 1)) (by positivity)
  have hle : ε / (M + 1) ≤ ε := div_le_self hε.le (by linarith)
  set S₁ := max (max a (S + 1)) 1
  have hS1 : S < S₁ := by linarith [(le_max_right a (S + 1)).trans (le_max_left _ (1 : ℝ))]
  refine ⟨S₁, hS1, one_pos.trans_le (le_max_right _ _), fun p => ?_⟩
  obtain ⟨s, t⟩ := p
  rcases lt_or_ge s S₁ with hs | hs
  · have : cutf S₁ f =ᶠ[𝓝 (s, t)] fun _ => 0 := by
      filter_upwards [(continuous_fst.tendsto (s, t)).eventually (gt_mem_nhds hs)] with q hq
      exact cutf_zero f (le_of_lt hq)
    rw [this.fderiv_eq, this.self_of_nhds, fderiv_fun_const]
    simp [hε.le]
  · have h1 := ha s t (((le_max_left _ _).trans (le_max_left _ _)).trans hs)
    refine ⟨(cutf_norm _ _ _).trans (h1.1.trans hle), ?_⟩
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => Real.smoothTransition (p.1 - S₁)) (deriv Real.smoothTransition (s - S₁) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      HasDerivAt.comp_hasFDerivAt (s, t) (h₂ := Real.smoothTransition) (hχ.differentiable (by simp) (s - S₁)).hasDerivAt ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).sub_const S₁)
    have d2 := ((hf.contDiffAt (mem_end (t := t) (hS1.trans_le hs))).differentiableAt (by simp)).hasFDerivAt
    have d3 : HasFDerivAt (cutf S₁ f) _ (s, t) := d1.smul d2
    rw [d3.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    have b0 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have b1 : ‖Real.smoothTransition (s - S₁) • fderiv ℝ f (s, t) v‖ ≤ ε / (M + 1) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (((fderiv ℝ f (s, t)).le_opNorm v).trans ?_)
      exact mul_le_mul_of_nonneg_right h1.2 (norm_nonneg _)
    have b2 : ‖(deriv Real.smoothTransition (s - S₁) * v.1) • f (s, t)‖ ≤ (M * ‖v‖) * (ε / (M + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hM' _ (by linarith)) b0 (abs_nonneg _) hM0) h1.1 (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    field_simp
    ring

/-- complex number of a pair -/
private noncomputable def toc : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem toc_apply (q : ℝ × ℝ) : toc q = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by simp [toc, mul_comm]

/-- straightening of the domain -/
private theorem ob_psi {δ : ℝ × ℝ → ℝ × ℝ} {S : ℝ} (h1 : ContDiffOn ℝ ∞ δ (Ioi S ×ˢ univ)) (h2 : ∀ s t, S < s → δ (s, t + 1) = δ (s, t)) (h3 : C1s δ) :
    ∃ (D : ℂ ≃ₜ ℂ) (S' : ℝ), S < S' ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧ ∀ s t, S' < s → D (cylInf s t) = cylInf (s + (δ (s, t)).1) (t + (δ (s, t)).2) := by
  have f1 : ContDiffOn ℝ ∞ (fun p => toc (δ p)) (Ioi S ×ˢ univ) := (ContinuousLinearMap.contDiff (𝕜 := ℝ) toc).comp_contDiffOn h1
  have f2 : ∀ s t, S < s → toc (δ (s, t + 1)) = toc (δ (s, t)) := fun s t hs => by rw [h2 s t hs]
  have f3 : C1s fun p => toc (δ p) := h3.clm toc (s₀ := S) fun s t hs => (h1.contDiffAt (mem_end hs)).differentiableAt (by simp)
  obtain ⟨S₁, hS, hS0, hb⟩ := cutf_C1 f1 f3 (ε := 1 / 100) (by norm_num)
  set f := cutf S₁ (fun p => toc (δ p)) with hf
  let G : ℂ → ℂ := fun z => f (lg z)
  have hG : ContDiff ℝ ∞ G := cutf_desc hS hS0 f1 f2
  let ψ : ℂ → ℂ := fun z => z * Complex.exp (2 * Real.pi * G z)
  have hexp : ContDiff ℝ ∞ Complex.exp := (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul (hexp.comp (contDiff_const.mul hG))
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  have nG : ∀ z, ‖(2 * Real.pi * G z : ℂ)‖ ≤ 7 / 100 := fun z => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, Complex.norm_ofNat]
    nlinarith [(hb (lg z)).1, norm_nonneg (G z)]
  have hD : ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have d1 := (hG.differentiable (by simp) z).hasFDerivAt
    have d2 := ((d1.const_mul (2 * Real.pi : ℂ))).cexp
    have d3 : HasFDerivAt ψ _ z := (hasFDerivAt_id (𝕜 := ℝ) z).mul d2
    rw [d3.fderiv]
    set E := Complex.exp (2 * Real.pi * G z)
    have e1 : ‖E - 1‖ ≤ 14 / 100 := (Complex.norm_exp_sub_one_le ((nG z).trans (by norm_num))).trans (by linarith [nG z])
    have e2 : ‖E‖ ≤ 114 / 100 := by
      have := norm_add_le (E - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    have e3 : ‖z * ((2 * Real.pi) * fderiv ℝ G z v)‖ ≤ 1 / 100 * ‖v‖ := by
      by_cases hz : z = 0
      · rw [hz, zero_mul, norm_zero]; positivity
      · have g1 := (ob_desc (s₁ := (lg z).1 - 1) (cutf_smooth hS f1).contDiffOn (cutf_per hS f2) hz (by linarith)).2 v
        have g2 : ‖fderiv ℝ G z v‖ ≤ 1 / 100 * (‖v‖ / (2 * Real.pi * ‖z‖)) := by
          change ‖fderiv ℝ (fun z => cutf S₁ (fun p => toc (δ p)) (lg z)) z v‖ ≤ _
          rw [g1]
          refine ((fderiv ℝ f (lg z)).le_opNorm _).trans (mul_le_mul (hb _).2 ((pr_norm _).trans (le_of_eq ?_)) (norm_nonneg _) (by norm_num))
          rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, Complex.norm_ofNat]
        have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, Complex.norm_ofNat]
        calc ‖z‖ * (2 * Real.pi * ‖fderiv ℝ G z v‖) ≤ ‖z‖ * (2 * Real.pi * (1 / 100 * (‖v‖ / (2 * Real.pi * ‖z‖)))) := by gcongr
          _ = 1 / 100 * ‖v‖ := by field_simp
    have e4 : ∀ X : ℂ, X = (E - 1) * v + E * (z * ((2 * Real.pi) * fderiv ℝ G z v)) → ‖X‖ ≤ 1 / 2 * ‖v‖ := fun X hX => by
      rw [hX]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul E]
      have := mul_le_mul e2 e3 (norm_nonneg _) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right e1 (norm_nonneg v), norm_nonneg v]
    apply e4
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id]
    ring
  obtain ⟨D, hD1, hD2⟩ := exists_homeomorph_of_norm_fderiv_sub_id_le ψ hψ hD
  refine ⟨D, S₁ + 1, by linarith, by rw [hD1]; exact hψ, hD2, fun s t hs => ?_⟩
  rw [hD1]
  simp only [ψ, G]
  have hcy : f (lg (cylInf s t)) = f (s, t) := ob_desc_cyl (cutf_per hS f2) s t
  rw [hcy, hf, cutf_one _ (by simp only; linarith), toc_apply, cylInf_eq, cylInf_eq, cis_add, mul_add (2 * Real.pi) s, Real.exp_add, Complex.ofReal_mul]
  have : Complex.exp (2 * Real.pi * (((δ (s, t)).1 : ℂ) + ((δ (s, t)).2 : ℂ) * Complex.I)) = (Real.exp (2 * Real.pi * (δ (s, t)).1) : ℂ) * cis (δ (s, t)).2 := by
    rw [cis, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

/-- proper injective maps -/
private theorem ob_proper {Q : Set (V 1)} (hQ : IsClosed Q) {e : ℂ → V 1} (he : Continuous e) (hi : Function.Injective e) (nQ : ∀ z, e z ∉ Q)
    (hp : ∀ K, IsCompact K → Disjoint K Q → Bornology.IsBounded (e ⁻¹' K)) :
    (∀ z₀, ∀ W ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (e z₀), ∀ z, e z ∈ N → z ∈ W) ∧ ∀ y, y ∉ Q → y ∉ range e → ∃ N ∈ 𝓝 y, ∀ z, e z ∉ N := by
  have key : ∀ y ∉ Q, ∃ N ∈ 𝓝 y, ∃ K : Set ℂ, IsCompact K ∧ ∀ z, e z ∈ N → z ∈ K := fun y hy => by
    obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hQ.isOpen_compl.mem_nhds hy)
    have h2 := hp _ (isCompact_closedBall y r) (disjoint_left.2 fun z hz => h1 hz)
    exact ⟨_, closedBall_mem_nhds y hr, _, h2.isCompact_closure, fun z hz => subset_closure hz⟩
  constructor
  · intro z₀ W hW
    obtain ⟨N, hN, K, hK, h1⟩ := key _ (nQ z₀)
    obtain ⟨W', hW', oW, zW⟩ := _root_.mem_nhds_iff.1 hW
    have h2 : IsClosed (e '' (K \ W')) := ((hK.diff oW).image he).isClosed
    refine ⟨N ∩ (e '' (K \ W'))ᶜ, inter_mem hN (h2.isOpen_compl.mem_nhds ?_), fun z hz => ?_⟩
    · rintro ⟨z, hz, he⟩; exact hz.2 (hi he ▸ zW)
    · by_contra hzW
      exact hz.2 ⟨z, ⟨h1 z hz.1, fun h => hzW (hW' h)⟩, rfl⟩
  · intro y hy hr
    obtain ⟨N, hN, K, hK, h1⟩ := key _ hy
    refine ⟨N ∩ (e '' K)ᶜ, inter_mem hN ((hK.image he).isClosed.isOpen_compl.mem_nhds ?_), fun z hz => hz.2 ⟨z, h1 z hz.1, rfl⟩⟩
    rintro ⟨z, -, hz⟩; exact hr ⟨z, hz⟩

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1} {Tb : ℝ × ℂ → V 1} {c : ℝ}
  {Φ : ℝ → V 1 → V 1} {φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {σ : ℝ × ℝ × ℝ → ℝ}
private theorem BU.pos (B : BU Φ Tb φ σ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) (s : ℝ) : 0 < (φ s p).2.2 := by
  have hc : Continuous fun s => (φ s p).2.2 :=
    continuous_snd.comp (continuous_snd.comp (B.sm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hn : ∀ s, (φ s p).2.2 ≠ 0 := fun s h0 => by
    have h1 := B.grp (-s) s p
    rw [neg_add_cancel, B.zero] at h1
    have h2 : φ s p = ((φ s p).1, (φ s p).2.1, 0) := Prod.ext rfl (Prod.ext rfl h0)
    have h3 := B.r0 (-s) (φ s p).1 (φ s p).2.1
    rw [← h2, h1] at h3
    exact hp.ne' h3
  by_contra hs
  obtain ⟨s', hs'⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨s, not_lt.1 hs⟩ ⟨0, by rw [B.zero]; exact hp.le⟩
  exact hn s' hs'

private theorem Pj_flow (B : BU Φ Tb φ σ) (s : ℝ) (p : ℝ × ℝ × ℝ) : Pj φ σ (φ s p) = Pj φ σ p := by
  rw [Pj, Pj, B.sfl, B.grp]; congr 1; ring

private theorem Pj_int (B : BU Φ Tb φ σ) (t x r : ℝ) (m : ℤ) : (Pj φ σ (t + m, x, r)).1 = (Pj φ σ (t, x, r)).1 + m ∧ (Pj φ σ (t + m, x, r)).2 = (Pj φ σ (t, x, r)).2 := by
  have h1 : Function.Periodic (fun t => ((Pj φ σ (t, x, r)).1 - t, (Pj φ σ (t, x, r)).2)) 1 := fun t => by
    simp only [Pj_per B]; refine Prod.ext ?_ rfl; simp only; ring
  have h2 := h1.int_mul m t
  simp only [mul_one] at h2
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg Prod.snd h2
  simp only at h3 h4
  exact ⟨by linarith, h4⟩

private theorem Tube.perZ (h : Tube P a b Tb c) (t : ℝ) (w : ℂ) (n : ℤ) : Tb (t + n, w) = Tb (t, w) := by
  have h1 : Function.Periodic (fun t => Tb (t, w)) 1 := fun t => h.per t w
  have := h1.int_mul n t
  simpa using this

private theorem isClosed_orbit (hH : IsStrictlyStarShapedLevel H) (h : Tube P a b Tb c) : IsCompact (range P.x) := by
  have h1 : range P.x = (fun t => Tb (t, 0)) '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro y ⟨τ, rfl⟩
      refine ⟨Int.fract (τ / P.T), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have h2 := h.perZ (Int.fract (τ / P.T)) 0 ⌊τ / P.T⌋
      rw [Int.fract_add_floor] at h2
      simp only
      rw [← h2, h.zer, mul_div_cancel₀ _ P.T_pos.ne']
    · rintro y ⟨t, -, rfl⟩
      simp only [h.zer]; exact mem_range_self _
  rw [h1]
  exact isCompact_Icc.image (h.sm.continuous.comp (continuous_id.prodMk continuous_const))

/-- the section, with a standard end -/
private theorem exists_Sec (hH : IsStrictlyStarShapedLevel H) (R : RF H Φ) (h : Tube P a b Tb c) (B : BU Φ Tb φ σ)
    (Qinv : ∀ s y, y ∉ range P.x → Φ s y ∉ range P.x)
    {g : ℂ → V 1} (gsm : ContDiff ℝ ∞ g) (glev : ∀ z, H (g z) = 1) (gQ : ∀ z, g z ∉ range P.x) (ginj : Function.Injective g)
    (gtr : ∀ z v (β : ℝ), fderiv ℝ g z v + β • reeb H (g z) = 0 → v = 0 ∧ β = 0)
    (gprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (g ⁻¹' K))
    (ghit : ∀ y, H y = 1 → y ∉ range P.x → ∀ n : ℝ, (∃ t > n, Φ t y ∈ range g) ∧ ∃ t < n, Φ t y ∈ range g)
    {w : ℝ × ℝ → V 1} {μ c₀ S : ℝ} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ × ℝ → ℝ × ℝ} (E : EN Tb φ σ w μ c₀ S p δ)
    (hw : ∀ s t, w (s, t) = g (cylInf s t)) (hμ : μ < 0) {δ0 : ℝ} (hδ0 : 0 < δ0) :
    ∃ (e : ℂ → V 1) (ε : ℝ), 0 < ε ∧ Sec H (range P.x) Φ e ∧
      (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧ (∀ t r : ℝ, 0 < r → r < ε → e (((r ^ (2 * Real.pi / μ) : ℝ) : ℂ) * cis t) = Tb (t, (r : ℂ))) ∧
      ∀ z, e z ∈ range g ∨ ∃ t x r, |x| < δ0 ∧ 0 < r ∧ r < δ0 ∧ e z = Tb (pw (t, x, r)) := by
  have hcp := h.cpos
  have hpi := Real.pi_pos
  have Φc : Continuous fun q : ℝ × V 1 => Φ q.1 q.2 := R.sm.continuous
  have Qc := isClosed_orbit hH h
  obtain ⟨D, S', hS', D1, D2, D3⟩ := ob_psi E.dsm E.dper E.dc
  obtain ⟨ε₂, hε₂, hconj⟩ := B.conj 2 (min c δ0) (lt_min hcp hδ0)
  -- small variation of `x`
  obtain ⟨ε₃, hε₃, hx⟩ := ob_unifE (E := ℝ × ℝ × ℝ) (U := {q | |(φ q.2.1 (q.1, q.2.2.1, q.2.2.2)).2.1| < min (1 / 4) δ0})
    (isOpen_lt (continuous_fst.comp (continuous_snd.comp (B.sm.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1, q.2.2.2))))).abs continuous_const)
    (fun t => by change |(φ 0 (t, 0, 0)).2.1| < min (1 / 4) δ0; rw [B.zero, abs_zero]; positivity)
    (fun t k => by
      change |(φ k.1 (t + 1, k.2.1, k.2.2)).2.1| < min (1 / 4) δ0 ↔ |(φ k.1 (t, k.2.1, k.2.2)).2.1| < min (1 / 4) δ0
      have := B.eqv k.1 t k.2.1 k.2.2 1 0
      simp only [Int.cast_one, Int.cast_zero, add_zero] at this
      rw [this])
  obtain ⟨ε₄, hε₄, hσ⟩ := ob_unifE (E := ℝ × ℝ) (U := {q | |σ (q.1, q.2.1, q.2.2)| < min 1 (ε₃ / 2)})
    (isOpen_lt (B.ssm.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2))).abs continuous_const)
    (fun t => by change |σ (t, 0, 0)| < _; rw [(B.s0 _).2 rfl, abs_zero]; positivity)
    (fun t k => by change |σ (t + 1, k.1, k.2)| < _ ↔ |σ (t, k.1, k.2)| < _; rw [B.sper])
  set ε₅ := min (min (ε₂ / 2) (ε₃ / 2)) (min (ε₄ / 2) (min (1 / 8) (c / 2)))
  have hε₅ : 0 < ε₅ := by positivity
  obtain ⟨A₁, hA₁⟩ := E.small ε₅ hε₅
  set S₁ := max S' A₁
  have hS1 : S < S₁ := hS'.trans_le (le_max_left _ _)
  have sm : ∀ s t, S₁ < s → |(p (s, t)).2.1| ≤ ε₅ ∧ |(p (s, t)).2.2| ≤ ε₅ := fun s t hs => by
    have := (hA₁ s t ((le_max_right _ _).trans hs.le)).1
    exact ⟨(norm_fst_le (p (s, t)).2).trans this, (norm_snd_le (p (s, t)).2).trans this⟩
  have k2 : ε₅ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k3 : ε₅ ≤ ε₃ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k4 : ε₅ ≤ ε₄ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k5 : ε₅ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k6 : ε₅ ≤ c / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have sσ : ∀ s t, S₁ < s → |σ (p (s, t))| < min 1 (ε₃ / 2) := fun s t hs =>
    hσ (p (s, t)).1 (p (s, t)).2 (by
      obtain ⟨u1, u2⟩ := sm s t hs
      exact (max_le (u1.trans k4) (u2.trans k4)).trans_lt (by linarith))
  -- a level beyond which the page is not seen from the compact part
  have hK : IsCompact ((fun q : ℝ × V 1 => Φ q.1 q.2) '' (Icc (-2 : ℝ) 2 ×ˢ (g '' closedBall 0 (Real.exp (2 * Real.pi * S₁))))) :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).image gsm.continuous)).image Φc
  set K := (fun q : ℝ × V 1 => Φ q.1 q.2) '' (Icc (-2 : ℝ) 2 ×ˢ (g '' closedBall 0 (Real.exp (2 * Real.pi * S₁))))
  obtain ⟨ρ₁, hρ₁, hKρ⟩ := ob_unif (U := Tb ⁻¹' Kᶜ) (hK.isClosed.isOpen_compl.preimage h.sm.continuous) (fun t => by
      rintro ⟨⟨s, y⟩, ⟨-, z, -, rfl⟩, hy⟩
      exact Qinv s _ (gQ z) (by simp only at hy; rw [hy, h.zer]; exact mem_range_self _))
    (fun t w => by simp only [mem_preimage, h.per])
  obtain ⟨A₂, hA₂⟩ := E.small (ρ₁ / 2) (by positivity)
  set S₂ := max (max S₁ A₂) 0 + 1
  have hS12 : S₁ < S₂ := by linarith [(le_max_left S₁ A₂).trans (le_max_left _ (0 : ℝ))]
  have hS20 : 0 < S₂ := by linarith [le_max_right (max S₁ A₂) (0 : ℝ)]
  have hSS2 : S < S₂ := hS1.trans hS12
  -- the push
  let ση : ℝ × ℝ → ℝ := fun q => -σ (p q)
  have ησ : ContDiffOn ℝ ∞ ση (Ioi S ×ˢ univ) := (B.ssm.comp_contDiffOn E.psm).neg
  have ηp : ∀ s t, S < s → ση (s, t + 1) = ση (s, t) := fun s t hs => by
    simp only [ση]; rw [E.pper s t hs]; congr 1; exact B.sper _ _ _
  let η : ℂ → ℝ := fun z => cutf S₂ ση (lg z)
  have hη : ContDiff ℝ ∞ η := cutf_desc hSS2 hS20 ησ ηp
  have ηcyl : ∀ s t, η (cylInf s t) = cutf S₂ ση (s, t) := fun s t => ob_desc_cyl (cutf_per hSS2 ηp) s t
  have ηb : ∀ z, |η z| < min 1 (ε₃ / 2) := fun z => by
    rcases le_or_gt (lg z).1 S₂ with h1 | h1
    · simp only [η]; rw [cutf_zero _ h1, abs_zero]; positivity
    · refine (cutf_norm S₂ ση (lg z)).trans_lt ?_
      rw [Real.norm_eq_abs, abs_neg]; exact sσ (lg z).1 (lg z).2 (hS12.trans h1)
  let e0 : ℂ → V 1 := fun z => Φ (η z) (g z)
  have e0s : ContDiff ℝ ∞ e0 := R.sm.comp (hη.prodMk gsm)
  have e0l : ∀ z, H (e0 z) = 1 := fun z => (R.lev _ _).trans (glev z)
  have e0Q : ∀ z, e0 z ∉ range P.x := fun z => Qinv _ _ (gQ z)
  have pwn : ∀ s t, S₁ < s → ‖(pw (p (s, t))).2‖ < c := fun s t hs => by
    rw [pw_norm]; exact ((sm s t hs).2.trans k6).trans_lt (by linarith)
  -- short chords
  have near : ∀ s t s' t' τ, S₁ < s → S₁ < s' → |τ| < ε₃ → |τ| ≤ 2 → g (cylInf s t) = Φ τ (g (cylInf s' t')) → cylInf s t = cylInf s' t' := by
    intro s t s' t' τ hs hs' hτ hτ2 he
    rw [← hw, ← hw, E.eq s t (hS1.trans hs), E.eq s' t' (hS1.trans hs')] at he
    obtain ⟨u1, u2⟩ := sm s' t' hs'
    obtain ⟨c1, c2⟩ := hconj τ (p (s', t')) hτ2 (u2.trans (k2.trans (by linarith)))
    rw [c2] at he
    obtain ⟨i1, m, i2⟩ := h.inj _ _ _ _ (pwn s t hs) ((pw_norm _).trans_lt (c1.trans_le (min_le_left _ _))) he
    have r1 := E.rpos s t (hS1.trans hs)
    have r2 := B.pos (E.rpos s' t' (hS1.trans hs')) τ
    set q := φ τ (p (s', t')) with hq
    have i3 : (p (s, t)).2.2 = q.2.2 := by
      have : |(p (s, t)).2.2| = |q.2.2| := (pw_norm (p (s, t))).symm.trans ((congrArg norm i1).trans (pw_norm q))
      rwa [abs_of_pos r1, abs_of_pos r2] at this
    have i4 : cis (p (s, t)).2.1 = cis q.2.1 := by
      have : ((p (s, t)).2.2 : ℂ) * cis (p (s, t)).2.1 = (q.2.2 : ℂ) * cis q.2.1 := i1
      rw [← i3] at this
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 r1.ne') this
    obtain ⟨n, hn⟩ := cis_eq i4
    have i5 : |q.2.1| < 1 / 4 := lt_of_lt_of_le (hx (p (s', t')).1 (τ, (p (s', t')).2) (by
      refine max_lt hτ (max_lt ?_ ?_)
      · exact (u1.trans k3).trans_lt (by linarith)
      · exact (u2.trans k3).trans_lt (by linarith))) (min_le_left _ _)
    have i6 := (sm s t hs).1.trans k5
    have i7 : n = 0 := by
      have : |(n : ℝ)| < 1 := by
        have h1 : (n : ℝ) = q.2.1 - (p (s, t)).2.1 := by linarith
        rw [h1]; exact (abs_sub _ _).trans_lt (by linarith)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [i7, Int.cast_zero, add_zero] at hn
    have i8 : q = ((p (s, t)).1 + m, (p (s, t)).2.1, (p (s, t)).2.2) := Prod.ext i2 (Prod.ext hn i3.symm)
    have i9 := Pj_flow B τ (p (s', t'))
    rw [← hq, i8] at i9
    obtain ⟨j1, j2⟩ := Pj_int B (p (s, t)).1 (p (s, t)).2.1 (p (s, t)).2.2 m
    rw [i9] at j1 j2
    change _ = (Pj φ σ (p (s, t))).1 + _ at j1
    change _ = (Pj φ σ (p (s, t))).2 at j2
    rw [E.pj s t (hS1.trans hs), E.pj s' t' (hS1.trans hs')] at j1 j2
    simp only at j1
    have j3 : Real.exp (μ * (s' + (δ (s', t')).1)) = Real.exp (μ * (s + (δ (s, t)).1)) := congrArg Prod.snd j2
    have j4 := mul_left_cancel₀ hμ.ne (Real.exp_injective j3)
    have j5 : t' + (δ (s', t')).2 = t + (δ (s, t)).2 + m := by linarith
    apply D.injective
    rw [D3 s t ((le_max_left _ _).trans_lt hs), D3 s' t' ((le_max_left _ _).trans_lt hs'), j4, j5, cylInf_eq, cylInf_eq, cis_add _ (m : ℝ), cis_int, mul_one]
  have big : ∀ z, Real.exp (2 * Real.pi * S₁) < ‖z‖ → z ≠ 0 ∧ S₁ < (lg z).1 := fun z hz => by
    have h1 : 0 < ‖z‖ := (Real.exp_pos _).trans hz
    refine ⟨norm_pos_iff.1 h1, ?_⟩
    change S₁ < Real.log ‖z‖ / (2 * Real.pi)
    rw [lt_div_iff₀ (by positivity)]
    have := (Real.lt_log_iff_exp_lt h1).2 hz
    linarith
  have mixed : ∀ z z', S₂ < (lg z').1 → z' ≠ 0 → ∀ τ, |τ| < ε₃ → |τ| ≤ 2 → g z = Φ τ (g z') → z = z' := by
    intro z z' hz' h0 τ hτ hτ2 he
    have h1 : g z' = Φ (-τ) (g z) := by rw [he, R.grp, neg_add_cancel, R.zero]
    have h2 : z ∉ closedBall (0 : ℂ) (Real.exp (2 * Real.pi * S₁)) := fun hz => by
      have h3 : g z' ∈ K := ⟨(-τ, g z), ⟨abs_le.1 (by rw [abs_neg]; exact hτ2), z, hz, rfl⟩, h1.symm⟩
      rw [← cylInf_lg h0, ← hw, E.eq _ _ (hSS2.trans hz')] at h3
      refine hKρ (pw (p ((lg z').1, (lg z').2))).1 _ ?_ h3
      refine (pw_norm _).trans_lt ?_
      have h4 := (hA₂ (lg z').1 (lg z').2 (by linarith [(le_max_right S₁ A₂).trans (le_max_left _ (0 : ℝ))])).1
      exact ((norm_snd_le (p ((lg z').1, (lg z').2)).2).trans h4).trans_lt (by linarith)
    rw [mem_closedBall_zero_iff, not_le] at h2
    obtain ⟨h5, h6⟩ := big z h2
    have h7 := near (lg z).1 (lg z).2 (lg z').1 (lg z').2 τ h6 (hS12.trans hz') hτ hτ2 (by rw [cylInf_lg h5, cylInf_lg h0]; exact he)
    rwa [cylInf_lg h5, cylInf_lg h0] at h7
  have η0 : ∀ z, η z ≠ 0 → S₂ < (lg z).1 ∧ z ≠ 0 := fun z hz => by
    have h1 : S₂ < (lg z).1 := by
      by_contra h2; exact hz (cutf_zero _ (not_lt.1 h2))
    refine ⟨h1, ?_⟩
    rintro rfl
    simp only [lg, norm_zero, Real.log_zero, zero_div] at h1
    linarith
  have e0i : Function.Injective e0 := by
    intro z z' he
    have he' : Φ (η z) (g z) = Φ (η z') (g z') := he
    have q1 : g z = Φ (η z' - η z) (g z') := by
      have := congrArg (Φ (-η z)) he'
      rw [R.grp, R.grp, neg_add_cancel, R.zero] at this
      rw [this]; congr 1; ring
    have q2 : g z' = Φ (η z - η z') (g z) := by
      rw [q1, R.grp, sub_add_sub_cancel', sub_self, R.zero]
    have b1 := ηb z
    have b2 := ηb z'
    have b3 : |η z - η z'| < ε₃ ∧ |η z - η z'| ≤ 2 := by
      have := abs_sub (η z) (η z')
      have m1 := min_le_left 1 (ε₃ / 2)
      have m2 := min_le_right 1 (ε₃ / 2)
      constructor <;> linarith
    by_cases h1 : η z' = 0
    · by_cases h2 : η z = 0
      · rw [h1, h2, sub_self, R.zero] at q1; exact ginj q1
      · exact (mixed z' z (η0 z h2).1 (η0 z h2).2 _ b3.1 b3.2 q2).symm
    · exact mixed z z' (η0 z' h1).1 (η0 z' h1).2 _ (by rw [abs_sub_comm]; exact b3.1) (by rw [abs_sub_comm]; exact b3.2) q1
  have e0t : ∀ z v (β : ℝ), fderiv ℝ e0 z v + β • reeb H (e0 z) = 0 → v = 0 ∧ β = 0 := by
    intro z v β hv
    have d1 : HasFDerivAt e0 ((fderiv ℝ (fun q : ℝ × V 1 => Φ q.1 q.2) (η z, g z)).comp ((fderiv ℝ η z).prod (fderiv ℝ g z))) z :=
      HasFDerivAt.comp z (f := fun z => (η z, g z)) (R.sm.differentiable (by simp) (η z, g z)).hasFDerivAt
        ((hη.differentiable (by simp) z).hasFDerivAt.prodMk (gsm.differentiable (by simp) z).hasFDerivAt)
    rw [d1.fderiv] at hv
    change fderiv ℝ (fun q : ℝ × V 1 => Φ q.1 q.2) (η z, g z) (fderiv ℝ η z v, fderiv ℝ g z v) + β • reeb H (Φ (η z) (g z)) = 0 at hv
    rw [R.total _ (glev z), ← R.inv _ _ (glev z), ← map_smul, ← map_smul, ← map_add, ← map_add] at hv
    have h1 := R.dinj _ _ (hv.trans (map_zero _).symm)
    obtain ⟨h2, h3⟩ := gtr z v (fderiv ℝ η z v + β) (by rw [← h1, add_smul]; abel)
    subst h2
    rw [map_zero, zero_add] at h3
    exact ⟨rfl, h3⟩
  have e0p : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e0 ⁻¹' K) := by
    intro K' hK' hd
    refine (gprop ((fun q : ℝ × V 1 => Φ q.1 q.2) '' (Icc (-1 : ℝ) 1 ×ˢ K')) ((isCompact_Icc.prod hK').image Φc) ?_).subset ?_
    · rw [disjoint_left]
      rintro y ⟨⟨s, y'⟩, ⟨-, hy'⟩, rfl⟩
      exact Qinv _ _ (disjoint_left.1 hd hy')
    · intro z hz
      refine ⟨(-η z, e0 z), ⟨abs_le.1 (by rw [abs_neg]; exact (ηb z).le.trans (min_le_left _ _)), hz⟩, ?_⟩
      simp only [e0]; rw [R.grp, neg_add_cancel, R.zero]
  -- the change of parameter
  let T : ℂ → ℂ := fun z => D.symm (cis (-c₀) * z)
  let L : ℂ → ℂ := fun z => cis c₀ * D z
  have cc : ∀ z, cis c₀ * (cis (-c₀) * z) = z := fun z => by rw [← mul_assoc, ← cis_add, add_neg_cancel, cis_zero, one_mul]
  have cc' : ∀ z, cis (-c₀) * (cis c₀ * z) = z := fun z => by rw [← mul_assoc, cis_neg, one_mul]
  have LT : ∀ z, L (T z) = z := fun z => by simp only [L, T]; rw [D.apply_symm_apply, cc]
  have TL : ∀ z, T (L z) = z := fun z => by simp only [L, T]; rw [cc', D.symm_apply_apply]
  have Ts : ContDiff ℝ ∞ T := D2.comp (contDiff_const.mul contDiff_id)
  have Ls : ContDiff ℝ ∞ L := contDiff_const.mul D1
  have Ti : Function.Injective T := fun z z' he => by rw [← LT z, he, LT]
  have dT : ∀ z v, fderiv ℝ T z v = 0 → v = 0 := fun z v hv => by
    have d1 := HasFDerivAt.comp z (g := L) (f := T) (Ls.differentiable (by simp) (T z)).hasFDerivAt (Ts.differentiable (by simp) z).hasFDerivAt
    have d2 : L ∘ T = id := funext LT
    rw [d2] at d1
    have := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (d1.unique (hasFDerivAt_id z))
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, ContinuousLinearMap.id_apply] at this
    exact this.symm
  let e : ℂ → V 1 := fun z => e0 (T z)
  have eQ : ∀ z, e z ∉ range P.x := fun z => e0Q _
  have ei : Function.Injective e := e0i.comp Ti
  have es : ContDiff ℝ ∞ e := e0s.comp Ts
  have er : range e = range e0 := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨T z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨L z, by simp only [e]; rw [TL]⟩
  have ep : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K) := fun K' hK' hd => by
    have h1 := (e0p K' hK' hd).isCompact_closure.image Ls.continuous
    refine h1.isBounded.subset fun z hz => ⟨T z, subset_closure hz, LT z⟩
  obtain ⟨emb, cl⟩ := ob_proper Qc.isClosed es.continuous ei eQ ep
  have hit : ∀ y t, Φ t y ∈ range g → ∃ s, |s - t| < 1 ∧ Φ s y ∈ range e := by
    rintro y t ⟨z, hz⟩
    refine ⟨η z + t, by rw [add_sub_cancel_right]; exact (ηb z).trans_le (min_le_left _ _), ?_⟩
    rw [er]
    exact ⟨z, by simp only [e0]; rw [hz, R.grp]⟩
  -- the end
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (Real.exp (2 * Real.pi * (S₂ + 1)))).image Ls.continuous).isBounded.subset_closedBall 0
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, M < Real.exp (2 * Real.pi * s₁) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (2 * Real.pi * s)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    exact (h1.eventually_gt_atTop M).exists
  refine ⟨e, Real.exp (μ * s₁), Real.exp_pos _, ⟨hH, R.sm, R.zero, R.grp, R.dinj, R.lev, R.der, Qinv, es, fun z => e0l _, eQ, ei, ?_, emb, fun y _ => cl y, ?_, ?_⟩, ep, ?_, ?_⟩
  · intro z v β hv
    have d1 : HasFDerivAt e _ z := HasFDerivAt.comp z (g := e0) (f := T) (e0s.differentiable (by simp) (T z)).hasFDerivAt (Ts.differentiable (by simp) z).hasFDerivAt
    rw [d1.fderiv] at hv
    obtain ⟨h1, h2⟩ := e0t (T z) _ β hv
    exact ⟨dT z v h1, h2⟩
  · intro y hy hyQ
    obtain ⟨t, ht, h1⟩ := (ghit y hy hyQ 1).1
    obtain ⟨s, hs, h2⟩ := hit y t h1
    exact ⟨s, by linarith [(abs_lt.1 hs).1], h2⟩
  · intro y hy hyQ
    obtain ⟨t, ht, h1⟩ := (ghit y hy hyQ (-1)).2
    obtain ⟨s, hs, h2⟩ := hit y t h1
    exact ⟨s, by linarith [(abs_lt.1 hs).2], h2⟩
  · intro t r hr hr1
    set s' := Real.log r / μ
    have e1 : r = Real.exp (μ * s') := by simp only [s']; rw [mul_div_cancel₀ _ hμ.ne, Real.exp_log hr]
    have e2 : ((r ^ (2 * Real.pi / μ) : ℝ) : ℂ) * cis t = cylInf s' t := by
      rw [cylInf_eq, Real.rpow_def_of_pos hr]; congr 3; simp only [s']; ring
    have e3 : s₁ < s' := by
      rw [e1, Real.exp_lt_exp] at hr1
      exact (mul_lt_mul_left_of_neg hμ).1 hr1
    rw [e2]
    set z := T (cylInf s' t) with hz
    have hLz : L z = cylInf s' t := LT _
    have hzb : z ∉ closedBall (0 : ℂ) (Real.exp (2 * Real.pi * (S₂ + 1))) := fun h1 => by
      have h2 := hM ⟨z, h1, hLz⟩
      rw [mem_closedBall_zero_iff, cylInf_norm] at h2
      have : Real.exp (2 * Real.pi * s₁) < Real.exp (2 * Real.pi * s') := Real.exp_lt_exp.2 (by nlinarith)
      linarith
    rw [mem_closedBall_zero_iff, not_le] at hzb
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hzb)
    have hzl : S₂ + 1 < (lg z).1 := by
      change _ < Real.log ‖z‖ / (2 * Real.pi)
      rw [lt_div_iff₀ (by positivity)]
      have := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz0)).2 hzb
      linarith
    change e0 z = _
    obtain ⟨s₂, t₂, hzz, hs2⟩ : ∃ s₂ t₂, z = cylInf s₂ t₂ ∧ S₂ + 1 < s₂ := ⟨_, _, (cylInf_lg hz0).symm, hzl⟩
    have hS1s : S₁ < s₂ := by linarith
    have g1 : cylInf s' t = cylInf (s₂ + (δ (s₂, t₂)).1) (t₂ + c₀ + (δ (s₂, t₂)).2) := by
      rw [← hLz]; simp only [L]
      rw [hzz, D3 s₂ t₂ ((le_max_left _ _).trans_lt hS1s), cylInf_eq, cylInf_eq, show t₂ + c₀ + (δ (s₂, t₂)).2 = c₀ + (t₂ + (δ (s₂, t₂)).2) by ring, cis_add c₀]
      ring
    have g2 : s' = s₂ + (δ (s₂, t₂)).1 := by
      have := congrArg (fun z => (lg z).1) g1
      simpa only [lg_fst] using this
    have g3 : ∃ n : ℤ, t₂ + c₀ + (δ (s₂, t₂)).2 = t + n := by
      rw [cylInf_eq, cylInf_eq, ← g2] at g1
      exact cis_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') g1)
    obtain ⟨n, hn⟩ := g3
    simp only [e0]
    rw [hzz, ηcyl, cutf_one _ hs2.le, ← hw, E.eq _ _ (hS1.trans hS1s)]
    obtain ⟨u1, u2⟩ := sm s₂ t₂ hS1s
    have u3 := (hconj (-σ (p (s₂, t₂))) (p (s₂, t₂)) (by rw [abs_neg]; exact ((sσ s₂ t₂ hS1s).le.trans (min_le_left _ _)).trans (by norm_num)) (u2.trans (k2.trans (by linarith)))).2
    simp only [ση]
    rw [u3]
    change Tb (pw (Pj φ σ (p (s₂, t₂)))) = _
    rw [E.pj _ _ (hS1.trans hS1s), hn, ← g2, ← e1]
    simp only [pw, cis_zero, mul_one]
    exact h.perZ _ _ _
  · intro z
    by_cases hz : η (T z) = 0
    · left; exact ⟨T z, by simp only [e, e0]; rw [hz, R.zero]⟩
    · right
      obtain ⟨hl, h0⟩ := η0 _ hz
      obtain ⟨s₂, t₂, hzz, hs2⟩ : ∃ s₂ t₂, T z = cylInf s₂ t₂ ∧ S₂ < s₂ := ⟨_, _, (cylInf_lg h0).symm, hl⟩
      have hS1s : S₁ < s₂ := by linarith
      obtain ⟨u1, u2⟩ := sm s₂ t₂ hS1s
      have b1 := ηb (T z)
      have b2 : |η (T z)| ≤ 2 := by linarith [min_le_left 1 (ε₃ / 2)]
      have b3 : |η (T z)| < ε₃ := by linarith [min_le_right 1 (ε₃ / 2)]
      obtain ⟨c1, c2⟩ := hconj (η (T z)) (p (s₂, t₂)) b2 (u2.trans (k2.trans (by linarith)))
      have i5 := hx (p (s₂, t₂)).1 (η (T z), (p (s₂, t₂)).2) (by
        refine max_lt b3 (max_lt ?_ ?_)
        · exact (u1.trans k3).trans_lt (by linarith)
        · exact (u2.trans k3).trans_lt (by linarith))
      have r2 := B.pos (E.rpos s₂ t₂ (hS1.trans hS1s)) (η (T z))
      refine ⟨(φ (η (T z)) (p (s₂, t₂))).1, (φ (η (T z)) (p (s₂, t₂))).2.1, (φ (η (T z)) (p (s₂, t₂))).2.2, lt_of_lt_of_le i5 (min_le_right _ _), r2, (le_abs_self _).trans_lt (c1.trans_le (min_le_right _ _)), ?_⟩
      change Φ (η (T z)) (g (T z)) = _
      have hg : g (T z) = Tb (pw (p (s₂, t₂))) := by rw [hzz, ← hw, E.eq _ _ (hS1.trans hS1s)]
      rw [hg, c2]

/-- the end of the page seen in the tube -/
private theorem near_page (h : Tube P a b Tb c) {g : ℂ → V 1} (gc : Continuous g) (gQ : ∀ z, g z ∉ range P.x)
    {w : ℝ × ℝ → V 1} {μ c₀ S : ℝ} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ × ℝ → ℝ × ℝ} (E : EN Tb φ σ w μ c₀ S p δ)
    (hw : ∀ s t, w (s, t) = g (cylInf s t)) {δ0 : ℝ} (hδ0 : 0 < δ0) :
    ∃ ρ > 0, ρ ≤ c ∧ ∀ z t (w' : ℂ), ‖w'‖ < ρ → g z = Tb (t, w') → ∃ x r : ℝ, |x| < δ0 ∧ 0 < r ∧ w' = (r : ℂ) * cis x := by
  have hcp := h.cpos
  have hpi := Real.pi_pos
  obtain ⟨A, hA⟩ := E.small (min (δ0 / 2) (c / 2)) (by positivity)
  set S₁ := max (S + 1) A
  have hK : IsCompact (g '' closedBall 0 (Real.exp (2 * Real.pi * S₁))) := (isCompact_closedBall _ _).image gc
  obtain ⟨ρ, hρ, h1⟩ := ob_unif (U := Tb ⁻¹' (g '' closedBall 0 (Real.exp (2 * Real.pi * S₁)))ᶜ) (hK.isClosed.isOpen_compl.preimage h.sm.continuous) (fun t => by
      rintro ⟨z, -, hz⟩
      exact gQ z (by rw [hz, h.zer]; exact mem_range_self _)) (fun t w => by simp only [mem_preimage, h.per])
  refine ⟨min ρ c, lt_min hρ hcp, min_le_right _ _, fun z t w' hw' hz => ?_⟩
  have h2 : z ∉ closedBall (0 : ℂ) (Real.exp (2 * Real.pi * S₁)) := fun h3 => h1 t w' (hw'.trans_le (min_le_left _ _)) ⟨z, h3, hz⟩
  rw [mem_closedBall_zero_iff, not_le] at h2
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans h2
  have h3 : S₁ < (lg z).1 := by
    change S₁ < Real.log ‖z‖ / (2 * Real.pi)
    rw [lt_div_iff₀ (by positivity)]
    have := (Real.lt_log_iff_exp_lt hz0).2 h2
    linarith
  have h4 : S < (lg z).1 := by linarith [le_max_left (S + 1) A]
  have h5 := (hA (lg z).1 (lg z).2 ((le_max_right _ _).trans h3.le)).1
  have h6 := (norm_fst_le (p ((lg z).1, (lg z).2)).2).trans h5
  have h7 := (norm_snd_le (p ((lg z).1, (lg z).2)).2).trans h5
  rw [← cylInf_lg (norm_pos_iff.1 hz0), ← hw, E.eq _ _ h4] at hz
  obtain ⟨h8, -⟩ := h.inj _ _ _ _ ((pw_norm _).trans_lt (lt_of_le_of_lt h7 (by linarith [min_le_right (δ0 / 2) (c / 2)])))
    (hw'.trans_le (min_le_right _ _)) hz
  exact ⟨_, _, lt_of_le_of_lt h6 (by linarith [min_le_left (δ0 / 2) (c / 2)]), E.rpos _ _ h4, h8.symm⟩

/-- the antipodal map in the tube -/
private theorem anti_tube (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x) {J : V 1 → V 1 →L[ℝ] V 1}
    (hJ : IsCompatibleXiStructure H J) (hJe : ∀ x, J (-x) = J x) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) {μ : ℝ} {v : ℝ → V 1}
    (hv : IsAsymptoticEigen J P μ v) (hw : HasXiLoopWind P v 1) (h : Tube P v (fun t => J (P.x (P.T * t)) (v t)) Tb c) :
    ∃ δ0 > 0, ∃ K > 0, ∀ t w, ∃ w', ‖w'‖ ≤ K * ‖w‖ ∧ (‖w‖ < c → ‖w'‖ < c → -Tb (t, w) = Tb (t + 1 / 2, w')) ∧
      ∀ x r x' r' : ℝ, |x| < δ0 → 0 < r → |x'| < δ0 → 0 < r' → w = (r : ℂ) * cis x → w' ≠ (r' : ℂ) * cis x' := by
  obtain ⟨-, -, sp, -, -, -, -, sξ⟩ := even_level_symmetry H he
  obtain ⟨hf, -⟩ := ob_eig hH hJ hv
  set b : ℝ → V 1 := fun t => J (P.x (P.T * t)) (v t) with hb
  have hx : ∀ t, P.x (P.T * (t + 1 / 2)) = -P.x (P.T * t) := fun t => by rw [← hs]; congr 1; ring
  let m : ℝ → ℂ := fun t => cd v b (t + 1 / 2, -v t)
  have hmN : ∀ t, Nt v b (t + 1 / 2) (m t) = -v t := fun t =>
    Nt_cd hH h hf (t := t + 1 / 2) (by rw [hx]; exact (sξ _ _).2 (hf.xa t))
  have hmc : Continuous m := (cd_smooth hf).continuous.comp ((continuous_id.add continuous_const).prodMk hf.sa.continuous.neg)
  have hmp : Function.Periodic m 1 := fun t => by
    refine Nt_inj' hf (t + 1 / 2) ?_
    have h1 := hmN (t + 1)
    have h2 : ∀ w, Nt v b (t + 1 + 1 / 2) w = Nt v b (t + 1 / 2) w := fun w => by
      simp only [Nt]; rw [show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, hf.pa, hf.pb]
    rw [h2, hf.pa] at h1
    rw [h1, hmN]
  have hv0 : ∀ t, v t ≠ 0 := fun t h0 => by
    have := hf.pos t
    rw [h0] at this
    have h1 := ka_om_smul_left (0 : ℝ) (0 : V 1) (b t)
    rw [zero_smul, zero_mul] at h1
    linarith
  have hm0 : ∀ t, m t ≠ 0 := fun t h0 => hv0 t (by
    have := hmN t
    rw [h0, Nt_zero] at this
    exact (neg_eq_zero.1 this.symm))
  have hmpos : ∀ t, m t / ‖m t‖ ≠ 1 := fun t h1 => by
    have h2 : m t = (‖m t‖ : ℂ) := by
      rwa [div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.2 (hm0 t))] at h1
    have h3 := hmN t
    rw [h2] at h3
    refine neg_apply_add_half_ne_smul_of_even H hH he J hJ hJe P hs μ v hv 1 odd_one hw (t + 1 / 2) ‖m t‖ (norm_pos_iff.2 (hm0 t)) ?_
    rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring, hf.pa, ← h3]
    simp [Nt]
  obtain ⟨t₁, -, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by simp⟩ hmc.norm.continuousOn
  have hDc : Continuous fun t => ‖m t / ‖m t‖ - 1‖ := ((hmc.div (Complex.continuous_ofReal.comp hmc.norm) (fun t => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hm0 t)))).sub continuous_const).norm
  obtain ⟨t₂, -, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by simp⟩ hDc.continuousOn
  have hK : ∀ t, ‖m t‖ ≤ ‖m t₁‖ := fun t => by
    obtain ⟨y, hy, hy'⟩ := hmp.exists_mem_Ico₀ one_pos t
    rw [hy']; exact h1 ⟨hy.1, hy.2.le⟩
  set d := ‖m t₂ / ‖m t₂‖ - 1‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (hmpos t₂))
  have hD : ∀ t, d ≤ ‖m t / ‖m t‖ - 1‖ := fun t => by
    obtain ⟨y, hy, hy'⟩ := hmp.exists_mem_Ico₀ one_pos t
    rw [hy']; exact h2 ⟨hy.1, hy.2.le⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.continuous_iff.1 cis_smooth.continuous 0 d hd0
  refine ⟨δ / 2, by positivity, ‖m t₁‖, norm_pos_iff.2 (hm0 _), fun t w => ⟨m t * w, ?_, fun hw1 hw2 => ?_, ?_⟩⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _)
  · rw [h.eq _ _ hw1, h.eq _ _ hw2, ← sp, hx]
    congr 1
    have hbt : -b t = Nt v b (t + 1 / 2) (m t * Complex.I) := by
      have e1 : J (P.x (P.T * t)) (-v t) = -b t := by rw [map_neg]
      have e2 : ∀ y, J (P.x (P.T * t)) y = J (P.x (P.T * (t + 1 / 2))) y := fun y => by rw [hx, hJe]
      have e3 := (hJ.2 _ (P.mem (P.T * (t + 1 / 2))) _ _ (hf.xa (t + 1 / 2)) (hf.xa (t + 1 / 2))).2.1
      rw [← e1, ← hmN t, e2]
      simp only [Nt, map_add, map_smul]
      change (m t).re • b (t + 1 / 2) + (m t).im • J (P.x (P.T * (t + 1 / 2))) (J (P.x (P.T * (t + 1 / 2))) (v (t + 1 / 2))) = _
      rw [e3]
      simp; abel
    have e4 : -Nt v b t w = w.re • (-v t) + w.im • (-b t) := by simp only [Nt]; module
    rw [neg_add, e4, hbt, ← hmN t, ← Nt_smul, ← Nt_smul, ← Nt_add]
    congr 2
    apply Complex.ext <;> simp <;> ring
  · intro x r x' r' hx1 hr hx1' hr' hw1 hw2
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have e1 : m t = ((r' / r : ℝ) : ℂ) * cis (x' - x) := by
      rw [hw1] at hw2
      have e0 : cis x' = cis (x' - x) * cis x := by rw [← cis_add, sub_add_cancel]
      rw [e0] at hw2
      have := cis_ne x
      push_cast
      field_simp
      apply mul_right_cancel₀ this
      linear_combination hw2
    have e2 : ‖m t‖ = r' / r := by
      rw [e1, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e3 : m t / ‖m t‖ = cis (x' - x) := by
      rw [e2, e1, mul_div_cancel_left₀]
      exact Complex.ofReal_ne_zero.2 (by positivity)
    have e4 := h3 (x' - x) (by
      rw [Real.dist_eq, sub_zero]; exact (abs_sub x' x).trans_lt (by linarith))
    rw [cis_zero, dist_eq_norm, ← e3] at e4
    exact absurd (hD t) (not_le.2 e4)

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1} {Tb : ℝ × ℂ → V 1} {c : ℝ}
  {Φ : ℝ → V 1 → V 1} {φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {σ : ℝ × ℝ × ℝ → ℝ}
/-- near the binding, the section is the half-plane of positive reals -/
private theorem sec_near (h : Tube P a b Tb c) {e : ℂ → V 1} (S : Sec H (range P.x) Φ e) {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    (he : ∀ t r : ℝ, 0 < r → r < ε → e (((r ^ κ : ℝ) : ℂ) * cis t) = Tb (t, (r : ℂ))) :
    ∃ ρ > 0, ρ ≤ c ∧ ∀ z t (w : ℂ), ‖w‖ < ρ → e z = Tb (t, w) → ∃ r : ℝ, 0 < r ∧ w = r := by
  set ε' := min ε c
  have hε' : 0 < ε' := lt_min hε h.cpos
  have hK : IsCompact (e '' closedBall 0 (ε' ^ κ)) := (isCompact_closedBall _ _).image S.esm.continuous
  obtain ⟨ρ, hρ, h1⟩ := ob_unif (U := Tb ⁻¹' (e '' closedBall 0 (ε' ^ κ))ᶜ) (hK.isClosed.isOpen_compl.preimage h.sm.continuous) (fun t => by
      rintro ⟨z, -, hz⟩
      exact S.nQ z (by rw [hz, h.zer]; exact mem_range_self _)) (fun t w => by simp only [mem_preimage, h.per])
  refine ⟨min ρ c, lt_min hρ h.cpos, min_le_right _ _, fun z t w hw hz => ?_⟩
  have h2 : z ∉ closedBall (0 : ℂ) (ε' ^ κ) := fun h3 => h1 t w (hw.trans_le (min_le_left _ _)) ⟨z, h3, hz⟩
  rw [mem_closedBall_zero_iff, not_le] at h2
  have hz0 : 0 < ‖z‖ := (Real.rpow_pos_of_pos hε' _).trans h2
  set r := ‖z‖ ^ κ⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hz0 _
  have r1 : r ^ κ = ‖z‖ := by simp only [r]; rw [← Real.rpow_mul hz0.le, inv_mul_cancel₀ hκ.ne, Real.rpow_one]
  have r2 : r < ε' := by
    rw [← r1] at h2
    exact (Real.rpow_lt_rpow_iff_of_neg hε' hr hκ).1 h2
  obtain ⟨x, hx⟩ := cis_surj (norm_pos_iff.1 hz0)
  have h4 := he x r hr (r2.trans_le (min_le_left _ _))
  rw [r1, ← hx, hz] at h4
  obtain ⟨h5, -⟩ := h.inj _ _ _ _ (hw.trans_le (min_le_right _ _)) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact r2.trans_le (min_le_right _ _)) h4
  exact ⟨r, hr, h5⟩

private theorem exists_Col (h : Tube P a b Tb c) (B : BU Φ Tb φ σ) {e : ℂ → V 1} (S : Sec H (range P.x) Φ e) {κ ε : ℝ} (hκ : κ < 0) (hε : 0 < ε)
    (he : ∀ t r : ℝ, 0 < r → r < ε → e (((r ^ κ : ℝ) : ℂ) * cis t) = Tb (t, (r : ℂ))) {F : V 1 → ℂ}
    (F1 : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    (F2 : ∀ y, H y = 1 → y ∉ range P.x → y ∉ range e → ∀ a b, Sec.First Φ e (-1) y a → Sec.First Φ e 1 y b → F y = cis (obκ (a, b))) :
    ∃ Kh ε', Col H (range P.x) e F Tb Kh κ ε' := by
  obtain ⟨Kh, K1, K2, K3, K4, K5, K6, ε₁, hε₁, K7⟩ := ob_phase B.ssm B.s0 B.spos B.sper B.sder
  obtain ⟨ρ, hρ, hρc, hn⟩ := sec_near h S hκ hε he
  -- bound for the crossing times
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).exists_bound_of_continuousOn
    B.ssm.continuous.continuousOn
  have hM' : ∀ t x r, |x| ≤ 1 → |r| ≤ 1 → |σ (t, x, r)| ≤ M := fun t x r hx hr => by
    have h1 : Function.Periodic (fun t => σ (t, x, r)) 1 := fun t => B.sper t x r
    have h2 := h1.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one] at h2
    rw [← h2]
    exact hM (Int.fract t, x, r) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hx, abs_le.1 hr⟩
  obtain ⟨ε₂, hε₂, hconj⟩ := B.conj M (min ρ ε) (lt_min hρ hε)
  set ε' := min (min c ε) (min (min ε₁ ε₂) 1) with hε'd
  have hcp := h.cpos
  have hε' : 0 < ε' := by positivity
  have l1 : ε' ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε' ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε' ≤ ε₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l4 : ε' ≤ ε₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l5 : ε' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hTQ : ∀ y, y ∈ range P.x ↔ ∃ t, y = Tb (t, 0) := fun y => by
    constructor
    · rintro ⟨τ, rfl⟩; exact ⟨τ / P.T, by rw [h.zer, mul_div_cancel₀ _ P.T_pos.ne']⟩
    · rintro ⟨t, rfl⟩; rw [h.zer]; exact mem_range_self _
  -- the hits of `x = 0`
  have hit : ∀ p : ℝ × ℝ × ℝ, p.2.1 = 0 → 0 < p.2.2 → p.2.2 < ε → Tb (pw p) ∈ range e := fun p h1 h2 h3 => by
    have : pw p = (p.1, (p.2.2 : ℂ)) := by simp only [pw, h1, cis_zero, mul_one]
    rw [this, ← he _ _ h2 h3]; exact mem_range_self _
  have nhit : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → p.2.1 < 1 → 0 < p.2.2 → p.2.2 < ρ → Tb (pw p) ∉ range e := by
    rintro p h1 h2 h3 h4 ⟨z, hz⟩
    obtain ⟨r, hr, h5⟩ := hn z (pw p).1 (pw p).2 (by rw [pw_norm, abs_of_pos h3]; exact h4) hz
    have h6 : (p.2.2 : ℂ) * cis p.2.1 = r := h5
    have h7 : p.2.2 = r := by
      have := congrArg norm h6
      rwa [norm_mul, cis_norm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3, abs_of_pos hr] at this
    rw [← h7] at h6
    obtain ⟨n, hn⟩ := cis_eq_one.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h3.ne') (h6.trans (mul_one _).symm))
    rw [hn] at h1 h2
    have a1 : 0 < n := by exact_mod_cast h1
    have a2 : n < 1 := by exact_mod_cast h2
    omega
  have KFz : ∀ t x r, 0 ≤ x → x < 1 → 0 < r → r < ε' → F (Tb (t, (r : ℂ) * cis x)) = cis (Kh (t, x, r)) := by
    intro t x r hx0 hx1 hr hr1
    set p : ℝ × ℝ × ℝ := (t, x, r)
    change F (Tb (pw p)) = _
    have hyQ : Tb (pw p) ∉ range P.x := fun h1 => by
      obtain ⟨t', ht'⟩ := (hTQ _).1 h1
      have h2 := (h.inj _ _ _ _ ((pw_norm p).trans_lt (by rw [abs_of_pos (show 0 < p.2.2 from hr)]; exact hr1.trans_le l1)) (by simpa using hcp) ht').1
      have h3 := pw_norm p
      rw [abs_of_pos (show 0 < p.2.2 from hr)] at h3
      exact hr.ne ((norm_zero.symm.trans (congrArg norm h2).symm).trans h3)
    rcases hx0.eq_or_lt with h0 | h0
    · have h1 := (F1 _ (h.lev _) hyQ).2 (hit p h0.symm hr (hr1.trans_le l2))
      have h2 : Kh p = 0 := by simp only [p, ← h0, K6]
      rw [h1, h2, cis_zero]
    have hyn := nhit p h0 hx1 hr (lt_of_lt_of_le hr1 (by
      by_contra hc
      have h1 := (hconj 0 (t, 0, min ε' ε₂) (by rw [abs_zero]; exact (abs_nonneg _).trans (hM' 0 0 0 (by simp) (by simp))) (by
        simp only; rw [abs_of_pos (lt_min hε' hε₂)]; exact min_le_right _ _)).1
      rw [B.zero, min_eq_left l4] at h1
      simp only at h1
      rw [abs_of_pos hε'] at h1
      exact hc (h1.le.trans (min_le_left _ _))))
    have pr : |p.2.2| ≤ ε₂ := by change |r| ≤ _; rw [abs_of_pos hr]; exact hr1.le.trans l4
    have r1 : |r| ≤ 1 := by rw [abs_of_pos hr]; exact hr1.le.trans l5
    set A := σ p
    set A' := σ (t, x - 1, r)
    have hA : 0 < A := (B.spos p).2 h0
    have hA' : A' < 0 := by
      rcases lt_trichotomy A' 0 with h1 | h1 | h1
      · exact h1
      · have := (B.s0 _).1 h1; simp only at this; linarith
      · have := (B.spos _).1 h1; simp only at this; linarith
    have bA : |A| ≤ M := hM' t x r (abs_le.2 ⟨by linarith, hx1.le⟩) r1
    have bA' : |A'| ≤ M := hM' t (x - 1) r (abs_le.2 ⟨by linarith, by linarith⟩) r1
    have shift : ∀ s, φ s p = ((φ s (t, x - 1, r)).1, (φ s (t, x - 1, r)).2.1 + 1, (φ s (t, x - 1, r)).2.2) := fun s => by
      have := B.eqv s t (x - 1) r 0 1
      simp only [Int.cast_one, Int.cast_zero, add_zero, sub_add_cancel] at this
      exact this
    have fr : ∀ s, |s| ≤ M → 0 < (φ s p).2.2 ∧ (φ s p).2.2 < min ρ ε ∧ Φ s (Tb (pw p)) = Tb (pw (φ s p)) := fun s hs => by
      obtain ⟨u1, u2⟩ := hconj s p hs pr
      exact ⟨B.pos hr s, (le_abs_self _).trans_lt u1, u2⟩
    have hx' : ∀ s, 0 < (φ s p).2.1 ↔ 0 < A + s := fun s => by rw [← B.spos, B.sfl]
    have hx'' : ∀ s, (φ s p).2.1 < 1 ↔ A' + s < 0 := fun s => by
      rw [shift]; simp only
      have e1 := B.sfl s (t, x - 1, r)
      have e2 := B.spos (φ s (t, x - 1, r))
      have e3 := B.s0 (φ s (t, x - 1, r))
      rw [e1] at e2 e3
      constructor
      · intro h1
        rcases lt_trichotomy (A' + s) 0 with h2 | h2 | h2
        · exact h2
        · have := e3.1 h2; linarith
        · have := e2.1 h2; linarith
      · intro h1
        rcases lt_trichotomy (φ s (t, x - 1, r)).2.1 0 with h2 | h2 | h2
        · linarith
        · have := e3.2 h2; linarith
        · have := e2.2 h2; linarith
    have f1 : Sec.First Φ e (-1) (Tb (pw p)) A := by
      refine ⟨hA, ?_, fun s hs1 hs2 => ?_⟩
      · obtain ⟨u1, u2, u3⟩ := fr (-1 * A) (by rw [neg_one_mul, abs_neg]; exact bA)
        rw [u3]
        exact hit _ ((B.s0 _).1 (by rw [B.sfl]; ring)) u1 (u2.trans_le (min_le_right _ _))
      · obtain ⟨u1, u2, u3⟩ := fr (-1 * s) (by rw [neg_one_mul, abs_neg, abs_of_pos hs1]; exact hs2.le.trans ((le_abs_self _).trans bA))
        rw [u3]
        exact nhit _ ((hx' _).2 (by linarith)) ((hx'' _).2 (by linarith)) u1 (u2.trans_le (min_le_left _ _))
    have f2 : Sec.First Φ e 1 (Tb (pw p)) (-A') := by
      refine ⟨by linarith, ?_, fun s hs1 hs2 => ?_⟩
      · obtain ⟨u1, u2, u3⟩ := fr (1 * -A') (by rw [one_mul, abs_neg]; exact bA')
        rw [u3]
        have h1 : (φ (1 * -A') (t, x - 1, r)).2.1 = 0 := (B.s0 _).1 (by rw [B.sfl]; ring)
        have h2 : pw (φ (1 * -A') p) = pw (φ (1 * -A') (t, x - 1, r)) := by
          rw [shift]; simp only [pw, cis_add, cis_one, mul_one]
        rw [shift] at u1 u2
        rw [h2]
        exact hit _ h1 u1 (u2.trans_le (min_le_right _ _))
      · obtain ⟨u1, u2, u3⟩ := fr (1 * s) (by rw [one_mul, abs_of_pos hs1]; exact hs2.le.trans ((neg_le_abs _).trans bA'))
        rw [u3]
        exact nhit _ ((hx' _).2 (by linarith)) ((hx'' _).2 (by linarith)) u1 (u2.trans_le (min_le_left _ _))
    rw [F2 _ (h.lev _) hyQ hyn _ _ f1 f2, K2 t x r hx0 hx1]
  refine ⟨Kh, ε', S.star, hκ, hε', h.sm, h.lev, h.per, fun t w t' w' h1 h2 h3 => h.inj _ _ _ _ (h1.trans_le l1) (h2.trans_le l1) h3,
    fun t w h1 => h.dinj _ _ (h1.trans_le l1), hTQ, fun t r h1 h2 => he t r h1 (h2.trans_le l2), K1, K3, K4, K5, K6,
    fun t x r h1 => K7 t x r (h1.le.trans l3), fun t x r h1 h2 => ?_⟩
  have h3 := KFz t (Int.fract x) r (Int.fract_nonneg _) (Int.fract_lt_one _) h1 h2
  have h4 : cis x = cis (Int.fract x) := by
    conv_lhs => rw [← Int.fract_add_floor x, cis_add, cis_int, mul_one]
  have h5 : Function.Periodic (fun x => Kh (t, x, r) - x) 1 := fun x => by simp only [K3]; ring
  have h6 := h5.int_mul ⌊x⌋ (Int.fract x)
  simp only [mul_one, Int.fract_add_floor] at h6
  have h7 : Kh (t, x, r) = Kh (t, Int.fract x, r) + ⌊x⌋ := by have := Int.fract_add_floor x; linarith
  rw [h4, h3, h7, cis_add, cis_int, mul_one]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the flow preserves the complement of a periodic orbit -/
private theorem ob_Qinv {H : V 1 → ℝ} {P : ReebOrbit H} {Φ : ℝ → V 1 → V 1} (RR : RF H Φ) : ∀ s y, y ∉ range P.x → Φ s y ∉ range P.x := by
  rintro s y hy ⟨τ, hτ⟩
  apply hy
  have h1 := RR.uniq (y := fun s => P.x (τ + s)) (M := |(-s)| + 1) (fun s _ => ⟨P.mem _, by
    have := (P.hasDerivAt (τ + s)).comp_const_add τ s
    exact this⟩) (s := -s) (by linarith)
  simp only [add_zero] at h1
  rw [hτ, RR.grp, neg_add_cancel, RR.zero] at h1
  exact ⟨_, h1⟩

private theorem ob_flowRF {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) : ∃ Φ, RF H Φ := by
  obtain ⟨Φ, r1, r2, r3, r4, r5, r6⟩ := exists_reebFlow H hH
  exact ⟨Φ, r1, r2, r3, r4, r5, fun t x hx => (r6 t x hx).1, fun t x hx => (r6 t x hx).2.1⟩

private theorem ob_traj {H : V 1 → ℝ} {Φ : ℝ → V 1 → V 1} (RR : RF H Φ) {y : ℝ → V 1} (hy : IsReebTrajectory H y) (s : ℝ) : y s = Φ s (y 0) :=
  RR.uniq (M := |s| + 1) (fun s _ => ⟨hy.1 s, hy.2 s⟩) (by linarith)

/-- a global section by a plane -/
private def SB (H : V 1 → ℝ) (P : ReebOrbit H) (e : ℂ → V 1) : Prop :=
  ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
    (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
    (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
    ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e

private theorem SB.ofSec {H : V 1 → ℝ} {P : ReebOrbit H} {e : ℂ → V 1} {Φ : ℝ → V 1 → V 1} (RR : RF H Φ) (S : Sec H (range P.x) Φ e)
    (hp : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) : SB H P e := by
  refine ⟨S.esm, fun z => ⟨S.mem z, S.nQ z⟩, S.inj, fun z => ⟨(injective_iff_map_eq_zero _).2 fun v hv => (S.tr z v 0 (by rw [hv]; simp)).1, ?_⟩, hp,
    fun y hy h0 => ?_⟩
  · rintro ⟨v, hv⟩
    have := (S.tr z v (-1) (by rw [hv]; simp)).2
    norm_num at this
  · obtain ⟨s, hs, h1⟩ := S.fwd _ (hy.1 0) h0
    obtain ⟨s', hs', h2⟩ := S.bwd _ (hy.1 0) h0
    exact ⟨⟨s, hs, by rw [ob_traj RR hy]; exact h1⟩, ⟨s', hs', by rw [ob_traj RR hy]; exact h2⟩⟩

private theorem exists_phase_function_of_global_section_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) :
    ∃ F : V 1 → ℂ,
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → ∀ a b : ℝ, 0 < a → 0 < b →
        y (-a) ∈ range e → y b ∈ range e → (∀ s, -a < s → s < b → y s ∉ range e) →
        F (y 0) = Complex.exp (((2 * Real.pi *
          (a / (2 * Real.sqrt (1 + a ^ 2)) * (1 - Real.smoothTransition (3 * a / (a + b) - 1)) +
            (1 - b / (2 * Real.sqrt (1 + b ^ 2))) * Real.smoothTransition (3 * a / (a + b) - 1)) : ℝ) : ℂ) *
          Complex.I) := by
  exact exists_phase_function_of_global_section H hH P e he hmem hinj himm hprop hret

private theorem exists_antipodal_global_section_with_standard_collar_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3)
    (he : ∀ x, H (-x) = H x) (hJe : ∀ x, J (-x) = J x) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U) :
    ∃ (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ),
      (ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
        (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
        (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
        ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
          (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) ∧
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      κ < 0 ∧
      0 < ε ∧
      ContDiff ℝ ∞ C ∧
      (∀ p, H (C p) = 1) ∧
      (∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)) ∧
      (∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)) ∧
      (∀ θ t, C (θ, t, 0) = P.x (P.T * t)) ∧
      (∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x) ∧
      (∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) ∧
      (∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m) ∧
      (∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))) ∧
      (∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))) ∧
      (∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)) ∧
      ∀ z z', e z ≠ -e z' := by
  obtain ⟨Φ, RR⟩ := ob_flowRF hH
  obtain ⟨U1, -, U3, U4, -, U6, U7⟩ := id hU
  obtain ⟨u1, u2, u3⟩ := U3 0
  obtain ⟨μ, v, hv, hw⟩ := exists_hasAsymptoticEigenvector_hasXiLoopWind_one_of_isFastPlane H hH J hJ P _ u1 u2
  have hμ : μ < 0 := by have := hv.2.1; linarith
  obtain ⟨Tb, c, φ, σ, h, B⟩ := exists_BU hH hJ hP hcz hv hw RR
  obtain ⟨c₀, S, p, δ, E⟩ := exists_EN hH hJ hv h B
  have une : ∀ z, U (0, z) ≠ 0 := fun z => u1.1.2.1 z (mem_univ _)
  let g : ℂ → V 1 := fun z => pageMap H U (0, z)
  have gsm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.comp z (g := proj H) (f := fun z => U (0, z)) (contDiffAt_aCoord_proj H hH _ (une z)).2 (contDiffOn_univ.1 u1.1.1).contDiffAt
  obtain ⟨g1, -, g3⟩ := isProperEmbedding_proj_of_isFastPlane H hH J hJ P _ u1 u2 (fun z => U4 (0, z))
  have dpm : ∀ z, DifferentiableAt ℝ (pageMap H U) (0, z) := fun z =>
    DifferentiableAt.comp (0, z) (g := proj H) (f := U) ((contDiffAt_aCoord_proj H hH _ (une z)).2.differentiableAt (by simp))
      (U1.differentiable (by exact_mod_cast (by omega : l ≠ 0)) _)
  have dg : ∀ z v, fderiv ℝ g z v = fderiv ℝ (pageMap H U) (0, z) (0, v) := fun z v => by
    have h1 : HasFDerivAt g ((fderiv ℝ (pageMap H U) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
      HasFDerivAt.comp z (f := fun y : ℂ => ((0, y) : ℝ × ℂ)) (dpm z).hasFDerivAt ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    rw [h1.fderiv]; rfl
  obtain ⟨δ0, hδ0, K, hK, hanti⟩ := anti_tube hH he hJ hJe hs hv.1 hw h
  obtain ⟨ρ, hρ, hρc, hng⟩ := near_page h gsm.continuous (fun z => U4 (0, z)) E (fun s t => rfl) hδ0
  have hδ1 : 0 < min (min δ0 c) (ρ / K) := lt_min (lt_min hδ0 h.cpos) (div_pos hρ hK)
  obtain ⟨e, ε, hε, Se, Sp, he', hcase⟩ := exists_Sec hH RR h B (ob_Qinv RR) gsm (fun z => proj_mem_energySurface H hH _ (une z)) (fun z => U4 (0, z)) g1
    (fun z v β hv0 => by
      obtain ⟨d, hd, v', hv'⟩ := U7 (0, z)
      have h1 : fderiv ℝ (pageMap H U) (0, z) (β * d, v + β • v') = 0 := by
        have : ((β * d, v + β • v') : ℝ × ℂ) = (0, v) + β • (d, v') := by ext <;> simp
        rw [this, map_add, map_smul, hv', ← dg]; exact hv0
      have h2 := U6 (0, z) (h1.trans (map_zero _).symm)
      obtain ⟨h3, h4⟩ := Prod.mk_eq_zero.1 h2
      have h5 : β = 0 := (mul_eq_zero.1 h3).resolve_right hd.ne'
      rw [h5, zero_smul, add_zero] at h4
      exact ⟨h4, h5⟩) g3
    (fun y hy hyQ n => exists_hit_of_isPlaneOpenBook_of_isCZAtLeast H hH J hJ P hcz l hl U hU (fun t => Φ t y)
      ⟨fun t => (RR.lev t y).trans hy, fun t => RR.der t y hy⟩ (by simp only [RR.zero]; exact hyQ) 0 n) E (fun s t => rfl) hμ hδ1
  have hA : ∀ z' t x r, |x| < min (min δ0 c) (ρ / K) → 0 < r → r < min (min δ0 c) (ρ / K) → e z' = Tb (pw (t, x, r)) → ∀ z, e z ≠ -e z' := by
    intro z' t x r hx1 hr hr1 hz' z hz
    have n1 : ‖(pw (t, x, r)).2‖ = r := by rw [pw_norm]; exact abs_of_pos hr
    obtain ⟨w', q1, q2, q3⟩ := hanti t (pw (t, x, r)).2
    rw [n1] at q1 q2
    have q4 : ‖w'‖ < ρ := by
      refine q1.trans_lt ?_
      have := hr1.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hK] at this; linarith
    have q5 := q2 (hr1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (q4.trans_le hρc)
    have q6 : e z = Tb (t + 1 / 2, w') := by rw [hz, hz']; exact q5
    have hxd : |x| < δ0 := hx1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rcases hcase z with ⟨y, hy⟩ | ⟨t₁, x₁, r₁, a1, a2, a3, a4⟩
    · obtain ⟨x', r', b1, b2, b3⟩ := hng y _ w' q4 (hy.trans q6)
      exact q3 x r x' r' hxd hr b1 b2 rfl b3
    · obtain ⟨b1, -⟩ := h.inj _ _ _ _ (by exact (pw_norm (t₁, x₁, r₁)).trans_lt ((abs_of_pos a2).trans_lt (a3.trans_le ((min_le_left _ _).trans (min_le_right _ _)))))
        (q4.trans_le hρc) (a4.symm.trans q6)
      exact q3 x r x₁ r₁ hxd hr (a1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) a2 rfl b1.symm
  have hdis : ∀ z z', e z ≠ -e z' := by
    intro z z' hz
    rcases hcase z' with ⟨y', hy'⟩ | ⟨t₁, x₁, r₁, a1, a2, a3, a4⟩
    · rcases hcase z with ⟨y, hy⟩ | ⟨t₁, x₁, r₁, a1, a2, a3, a4⟩
      · refine proj_ne_neg_proj_of_isFastPlane H hH he J hJ hJe P hP hcz hs _ u1 u2 u3 (fun z => U4 (0, z)) y y' ?_
        change g y = -g y'
        rw [hy, hy', hz]
      · exact hA z t₁ x₁ r₁ a1 a2 a3 a4 z' (by rw [hz, neg_neg])
    · exact hA z' t₁ x₁ r₁ a1 a2 a3 a4 z hz
  have hSB := SB.ofSec RR Se Sp
  obtain ⟨F, F1, F2, F3⟩ := exists_phase_function_of_global_section_aux H hH P e hSB.1 hSB.2.1 hSB.2.2.1 hSB.2.2.2.1 hSB.2.2.2.2.1 hSB.2.2.2.2.2
  have hκ : 2 * Real.pi / μ < 0 := div_neg_of_pos_of_neg (by positivity) hμ
  obtain ⟨Kh, ε', hCol⟩ := exists_Col h B Se hκ hε he' F2 (fun y hy hyQ hn a b h1 h2 => by
    have h3 := F3 (fun t => Φ t y) ⟨fun t => (RR.lev t y).trans hy, fun t => RR.der t y hy⟩ (by simp only [RR.zero]; exact hyQ) a b h1.1 h2.1
      (by have := h1.2.1; rwa [neg_one_mul] at this) (by have := h2.2.1; rwa [one_mul] at this) (fun s s1 s2 => by
        rcases lt_trichotomy s 0 with h | h | h
        · have := h1.2.2 (-s) (by linarith) (by linarith); rwa [neg_mul_neg, one_mul] at this
        · rw [h]; simp only [RR.zero]; exact hn
        · have := h2.2.2 s h s2; rwa [one_mul] at this)
    simp only [RR.zero] at h3
    exact h3)
  obtain ⟨C, ε'', hCC, hC0⟩ := hCol.exists_CC
  refine ⟨e, F, C, _, ε'', hSB, F1, F2, hCC.κneg, hCC.εpos, hCC.sm, hCC.lev, hCC.perθ, hCC.pert, fun θ t => by rw [hCC.zer, hC0, h.zer], hCC.nQ,
    hCC.phase, hCC.end1, hCC.inj, hCC.dinj, hCC.dinj0, hCC.nhd, hdis⟩

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3)
    (he : ∀ x, H (-x) = H x) (hJe : ∀ x, J (-x) = J x) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U) :
    ∃ (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ),
      (ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
        (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
        (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
        ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
          (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) ∧
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      κ < 0 ∧
      0 < ε ∧
      ContDiff ℝ ∞ C ∧
      (∀ p, H (C p) = 1) ∧
      (∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)) ∧
      (∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)) ∧
      (∀ θ t, C (θ, t, 0) = P.x (P.T * t)) ∧
      (∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x) ∧
      (∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) ∧
      (∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m) ∧
      (∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))) ∧
      (∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))) ∧
      (∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)) ∧
      ∀ z z', e z ≠ -e z' :=
  exists_antipodal_global_section_with_standard_collar_aux H hH J hJ P hP hcz he hJe hs l hl U hU

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `H` be even with strictly star-shaped level `S`, `J (-x) = J x`, and let `P = (x, T)` be a prime periodic Reeb
orbit of Conley–Zehnder index at least `3` with `x(t + T/2) = -x(t)`, the binding of an open book by
embedded fast finite-energy planes. Then there is a properly embedded plane `e : ℂ → S \ x(ℝ)`, transverse to
the Reeb field and met by all trajectories off `P` in forward and backward time, with a phase function
`F` and smooth collar coordinates `C (θ, t, r)` around `P` in which `F = exp (2πiθ)` and
`C (0, t, r) = e (r^κ exp (2πit))`, `κ < 0`, and such that `e(ℂ)` is disjoint from `-e(ℂ)`. -/
theorem exists_antipodal_global_section_with_standard_collar (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3)
    (he : ∀ x, H (-x) = H x) (hJe : ∀ x, J (-x) = J x) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U) :
    ∃ (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ),
      (ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
        (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
        (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
        ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
          (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) ∧
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      κ < 0 ∧
      0 < ε ∧
      ContDiff ℝ ∞ C ∧
      (∀ p, H (C p) = 1) ∧
      (∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)) ∧
      (∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)) ∧
      (∀ θ t, C (θ, t, 0) = P.x (P.T * t)) ∧
      (∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x) ∧
      (∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) ∧
      (∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m) ∧
      (∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))) ∧
      (∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))) ∧
      (∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)) ∧
      ∀ z z', e z ≠ -e z' := by
  first
  | exact _root_.solution H hH J hJ P hP hcz he hJe hs l hl U hU
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
