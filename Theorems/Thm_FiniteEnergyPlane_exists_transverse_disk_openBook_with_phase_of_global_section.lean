import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_GlobalSection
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
import Theorems.Thm_HryniewiczCriterion_exists_circle_param_of_image_eq
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_exists_eq_add_int_mul_of_proj_add_eq_of_isPrime
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_exists_periodic_isotopy_of_eq_id_off_ball
import Theorems.Thm_FiniteEnergyPlane_exists_norm_preserving_extension_of_circle_diffeo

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

private theorem ka_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private theorem ka_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

private theorem ka_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [ka_dot_comm, ka_dot_smul_right, ka_dot_comm]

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

namespace KAo
 open FiniteEnergyPlane
variable {n : ℕ}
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
/-- a compactly supported plane diffeomorphism is the time-one map of a path that is equivariant under integer shifts -/
private theorem ob_isotopy_periodic {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ} (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧ (∀ z, G (0, z) = z) ∧
      (∀ θ z, ψ (G (θ + 1, z)) = G (θ, z)) ∧ ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  exact exists_periodic_isotopy_of_eq_id_off_ball hψ hb hi hr₀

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
private theorem loc (S : Sec H Q Φ e) (z₀ : ℂ) : ∃ (ζ : V 1 → ℂ) (σ : V 1 → ℝ), (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ ζ y) ∧ (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ σ y) ∧
    ζ (e z₀) = z₀ ∧ σ (e z₀) = 0 ∧ (∀ᶠ y in 𝓝 (e z₀), H y = 1 → Φ (σ y) (e (ζ y)) = y) ∧
    ∀ᶠ q : ℂ × ℝ in 𝓝 (z₀, 0), σ (Φ q.2 (e q.1)) = q.2 ∧ ζ (Φ q.2 (e q.1)) = q.1 := by
  let m : ℝ × ℂ × ℝ → V 1 := fun q => q.1 • Φ q.2.2 (e q.2.1)
  have hm : ContDiff ℝ ∞ m := contDiff_fst.smul (S.sm.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (S.esm.comp (contDiff_fst.comp contDiff_snd))))
  have m0 : m (1, z₀, 0) = e z₀ := by simp [m, S.zero]
  -- the derivative of `m` at the base point
  have hd : ∀ γ v β, fderiv ℝ m (1, z₀, 0) (γ, v, β) = γ • e z₀ + (fderiv ℝ e z₀ v + β • reeb H (e z₀)) := by
    intro γ v β
    have hD := (hm.differentiable (by simp) (1, z₀, 0)).hasFDerivAt
    set D := fderiv ℝ m (1, z₀, 0)
    have a1 : D (1, 0, 0) = e z₀ := by
      have h1 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun c : ℝ => ((c, z₀, 0) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
      have h2 : HasDerivAt (fun c : ℝ => c • e z₀) (e z₀) 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (e z₀)
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m, S.zero]
    have a2 : D (0, v, 0) = fderiv ℝ e z₀ v := by
      have h1 := HasFDerivAt.comp z₀ (f := fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) hD
        ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
      have h2 : (m ∘ fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) = e := by ext1 z; simp [m, S.zero]
      rw [h2] at h1
      rw [h1.fderiv]; simp
    have a3 : D (0, 0, 1) = reeb H (e z₀) := by
      have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((1, z₀, s) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
      have h2 := S.der 0 (e z₀) (S.mem _)
      rw [S.zero] at h2
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m]
    have : ((γ, v, β) : ℝ × ℂ × ℝ) = γ • (1, 0, 0) + ((0, v, 0) + β • (0, 0, 1)) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, a1, a2, a3]
  have hinj : Function.Injective (fderiv ℝ m (1, z₀, 0)) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨γ, v, β⟩ h
    rw [hd] at h
    have h1 := congrArg (fderiv ℝ H (e z₀)) h
    have t1 := star_tangent S.star (S.esm.differentiable (by simp) z₀).hasFDerivAt S.mem v
    have t2 : fderiv ℝ H (e z₀) (reeb H (e z₀)) = 0 := by
      have h2 := S.der 0 (e z₀) (S.mem _)
      have := star_tangent S.star h2.hasFDerivAt (fun s => by rw [S.lev]; exact S.mem _) 1
      simpa [S.zero] using this
    rw [map_add, map_add, map_smul, map_smul, t1, t2, smul_zero, add_zero, add_zero, map_zero, smul_eq_mul] at h1
    have h3 : γ = 0 := (mul_eq_zero.1 h1).resolve_right (S.star.2.2 _ (S.mem _)).ne'
    subst h3
    rw [zero_smul, zero_add] at h
    obtain ⟨rfl, rfl⟩ := S.tr _ _ _ h
    rfl
  have hdim : Module.finrank ℝ (ℝ × ℂ × ℝ) = Module.finrank ℝ (V 1) := by
    rw [finrank_V1]; simp [Complex.finrank_real_complex]
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv' hdim hm hinj
  rw [m0] at h3
  have h4 : h.symm (e z₀) = (1, z₀, 0) := by
    have := h.left_inv h1; rwa [h2, m0] at this
  have hc : ContinuousAt h.symm (e z₀) := h3.self_of_nhds.continuousAt
  refine ⟨fun y => (h.symm y).2.1, fun y => (h.symm y).2.2, h3.mono fun y hy => contDiffAt_fst.comp _ (contDiffAt_snd.comp _ hy),
    h3.mono fun y hy => contDiffAt_snd.comp _ (contDiffAt_snd.comp _ hy), by simp [h4], by simp [h4], ?_, ?_⟩
  · have ht : h.target ∈ 𝓝 (e z₀) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2, m0] at this)
    have hp : ∀ᶠ y in 𝓝 (e z₀), 0 < (h.symm y).1 := (continuousAt_fst.comp hc).eventually (lt_mem_nhds (by simp [h4]))
    filter_upwards [ht, hp] with y hy hy2 hy3
    have h5 := h.right_inv hy
    rw [h2] at h5
    have h6 : (h.symm y).1 • Φ (h.symm y).2.2 (e (h.symm y).2.1) = y := h5
    have h7 : (h.symm y).1 = 1 := star_scale S.star hy2 (y := Φ (h.symm y).2.2 (e (h.symm y).2.1)) (by rw [S.lev]; exact S.mem _) (by rw [h6]; exact hy3)
    rwa [h7, one_smul] at h6
  · have hc2 : ContinuousAt (fun q : ℂ × ℝ => ((1, q.1, q.2) : ℝ × ℂ × ℝ)) (z₀, 0) := by fun_prop
    filter_upwards [hc2.eventually (h.open_source.mem_nhds h1)] with q hq
    have h5 := h.left_inv hq
    rw [h2] at h5
    have h6 : m (1, q.1, q.2) = Φ q.2 (e q.1) := by simp [m]
    rw [h6] at h5
    rw [h5]; exact ⟨rfl, rfl⟩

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

/-- `g` is a local phase of `F` at `y` -/
private def Pha (H : V 1 → ℝ) (F : V 1 → ℂ) (g : V 1 → ℝ) (y : V 1) : Prop :=
  DifferentiableAt ℝ g y ∧ ∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = cis (g y')

variable {H : V 1 → ℝ} {F : V 1 → ℂ}
/-- along a curve in the level on which `F` is known, a local phase is known up to a constant -/
private theorem Pha.curve {g : V 1 → ℝ} {y : V 1} (h : Pha H F g y) {γ : ℝ → V 1} {v : V 1} {a : ℝ} (hγ : HasDerivAt γ v a) (h0 : γ a = y)
    (hl : ∀ᶠ s in 𝓝 a, H (γ s) = 1) {ϑ : ℝ → ℝ} {ϑ' : ℝ} (hϑ : HasDerivAt ϑ ϑ' a) (hF : ∀ᶠ s in 𝓝 a, F (γ s) = cis (ϑ s)) :
    fderiv ℝ g y v = ϑ' := by
  subst h0
  have h1 := h.1.hasFDerivAt.comp_hasDerivAt a hγ
  have h2 : HasDerivAt (fun s => g (γ s) - ϑ s) (fderiv ℝ g (γ a) v - ϑ') a := h1.sub hϑ
  have h3 : ∀ᶠ s in 𝓝 a, cis (g (γ s) - ϑ s) = 1 := by
    filter_upwards [hl, hF, hγ.continuousAt.eventually h.2] with s a1 a2 a3
    have := cis_add (g (γ s) - ϑ s) (ϑ s)
    rw [sub_add_cancel, ← a3 a1, ← a2] at this
    exact (mul_right_cancel₀ (b := F (γ s)) (by rw [a2]; exact cis_ne _) (by rw [one_mul]; exact this)).symm
  have h4 := cis_loc h2.continuousAt.tendsto h3 h3.self_of_nhds
  have h5 := h2.unique ((hasDerivAt_const a (g (γ a) - ϑ a)).congr_of_eventuallyEq h4)
  linarith

/-- two local phases have the same derivative along the level -/
private theorem Pha.tan (hH : IsStrictlyStarShapedLevel H) {g g' : V 1 → ℝ} {y : V 1} (hy : H y = 1) (h : Pha H F g y) (h' : Pha H F g' y)
    {w : V 1} (hw : fderiv ℝ H y w = 0) : fderiv ℝ g y w = fderiv ℝ g' y w := by
  let γ : ℝ → V 1 := fun s => proj H (y + s • w)
  have hne := star_ne hH hy
  have hγ0 : γ 0 = y := by simp only [γ, zero_smul, add_zero]; exact tnb_proj_self H hH hy
  have hγ : HasDerivAt γ w 0 := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y
      simpa using this
    have h2 : HasFDerivAt (proj H) (fderiv ℝ (proj H) y) (y + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact ((contDiffAt_aCoord_proj H hH y hne).2.differentiableAt (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
    rw [tnb_proj_fderiv H hH hy hw] at h3
    exact h3
  have hl : ∀ᶠ s in 𝓝 (0 : ℝ), H (γ s) = 1 := by
    have hc : ContinuousAt (fun s : ℝ => y + s • w) 0 := by fun_prop
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds (by simpa using hne : y + (0 : ℝ) • w ≠ 0))] with s hs
    exact (proj_mem_energySurface H hH _ hs)
  refine h.curve hγ hγ0 hl (ϑ := fun s => g' (γ s)) ?_ ?_
  · have : HasFDerivAt g' (fderiv ℝ g' y) (γ 0) := by rw [hγ0]; exact h'.1.hasFDerivAt
    exact this.comp_hasDerivAt (0 : ℝ) hγ
  · have h5 : Tendsto γ (𝓝 0) (𝓝 y) := by have := hγ.continuousAt.tendsto; rwa [hγ0] at this
    filter_upwards [hl, h5.eventually h'.2] with s a1 a2 using a2 a1

variable {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ}
/-- outside the closed-off neighbourhood of the binding -/
private def Good (H : V 1 → ℝ) (Q : Set (V 1)) (C : ℝ × ℝ × ℝ → V 1) (ε : ℝ) (y : V 1) : Prop :=
  H y = 1 ∧ y ∉ Q ∧ ∀ θ t r, 0 < r → r < ε / 4 → y ≠ C (θ, t, r)

private theorem CC.circ (h : CC H Q e F C κ ε) (hH : IsStrictlyStarShapedLevel H) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) :
    IsClosed {y | y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r ≤ ρ ∧ y = C (θ, t, r)} := by
  have h1 : {y | y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r ≤ ρ ∧ y = C (θ, t, r)} = C '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc 0 ρ) := by
    have hred : ∀ θ t r, C (θ, t, r) = C (Int.fract θ, Int.fract t, r) := fun θ t r => by
      have p1 : Function.Periodic (fun θ => C (θ, t, r)) 1 := fun θ => h.perθ θ t r
      have p2 : Function.Periodic (fun t => C (Int.fract θ, t, r)) 1 := fun t => h.pert _ t r
      have a := p1.sub_int_mul_eq ⌊θ⌋ (x := θ)
      have b := p2.sub_int_mul_eq ⌊t⌋ (x := t)
      simp only [mul_one] at a b
      rw [← a]
      exact b.symm
    ext y
    constructor
    · rintro (hy | ⟨θ, t, r, h1, h2, rfl⟩)
      · obtain ⟨t, rfl⟩ := (h.Qeq y).1 hy
        rw [hred]
        exact ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨le_rfl, hρ.le⟩⟩, rfl⟩
      · rw [hred]
        exact ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨h1.le, h2⟩⟩, rfl⟩
    · rintro ⟨⟨θ, t, r⟩, ⟨-, -, h1, h2⟩, rfl⟩
      rcases h1.lt_or_eq with h1 | h1
      · exact Or.inr ⟨θ, t, r, h1, h2, rfl⟩
      · change 0 = r at h1
        subst h1
        left; rw [h.zer]; exact (h.Qeq _).2 ⟨t, rfl⟩
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image h.sm.continuous).isClosed

private theorem CC.dθ_eq (h : CC H Q e F C κ ε) {θ t r θ' t' r' : ℝ} (h1 : 0 < r) (h2 : r ≤ ε) (h3 : 0 < r') (h4 : r' ≤ ε)
    (he : C (θ, t, r) = C (θ', t', r')) : fderiv ℝ C (θ, t, r) (1, 0, 0) = fderiv ℝ C (θ', t', r') (1, 0, 0) := by
  obtain ⟨rfl, ⟨n, rfl⟩, m, rfl⟩ := h.inj _ _ _ _ _ _ h1 h2 h3 h4 he
  have hp : ∀ p : ℝ × ℝ × ℝ, C (p + ((m : ℝ), (n : ℝ), (0 : ℝ))) = C p := by
    rintro ⟨a, b, c⟩
    have p1 : Function.Periodic (fun θ => C (θ, b + n, c)) 1 := fun θ => h.perθ θ _ _
    have p2 : Function.Periodic (fun t => C (a, t, c)) 1 := fun t => h.pert _ t _
    have q1 := p1.int_mul m a
    have q2 := p2.int_mul n b
    simp only [mul_one] at q1 q2
    simp only [Prod.mk_add_mk, add_zero]
    rw [q1, q2]
  have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := C) (x := (θ, t, r)) ((m : ℝ), (n : ℝ), (0 : ℝ))
  rw [funext hp] at h5
  simp only [Prod.mk_add_mk, add_zero] at h5
  rw [h5]

/-- The field `W`: tangent to the levels, moving the phase at unit speed, and equal to `∂_θ C` in a collar. -/
private theorem exists_unit_field (hH : IsStrictlyStarShapedLevel H) (h : CC H Q e F C κ ε)
    (hph : ∀ y, H y = 1 → y ∉ Q → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧ (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = cis (g y')) ∧
      0 < fderiv ℝ g y (reeb H y)) :
    ∃ W : V 1 → V 1, ContDiff ℝ ∞ W ∧ (∃ K : Set (V 1), IsCompact K ∧ ∀ y, y ∉ K → W y = 0) ∧ (∀ y, fderiv ℝ H y (W y) = 0) ∧
      (∀ y, Good H Q C ε y → ∀ g, Pha H F g y → fderiv ℝ g y (W y) = 1) ∧
      ∀ θ t r, ε / 4 ≤ r → r ≤ ε / 2 → W (C (θ, t, r)) = fderiv ℝ C (θ, t, r) (1, 0, 0) := by
  have hε := h.εpos
  let T : V 1 → Set (V 1) := fun y => {w | fderiv ℝ H y w = 0 ∧ (Good H Q C ε y → ∀ g, Pha H F g y → fderiv ℝ g y w = 1) ∧
    ∀ θ t r, ε / 4 ≤ r → r ≤ ε / 2 → y = C (θ, t, r) → w = fderiv ℝ C (θ, t, r) (1, 0, 0)}
  have hT : ∀ y, Convex ℝ (T y) := by
    intro y w₁ h₁ w₂ h₂ a b ha hb hab
    refine ⟨by rw [map_add, map_smul, map_smul, h₁.1, h₂.1]; simp, fun hg g hp => ?_, fun θ t r h3 h4 h5 => ?_⟩
    · rw [map_add, map_smul, map_smul, h₁.2.1 hg g hp, h₂.2.1 hg g hp]; simpa using hab
    · rw [h₁.2.2 θ t r h3 h4 h5, h₂.2.2 θ t r h3 h4 h5, ← add_smul, hab, one_smul]
  have hHc := hH.1.continuous
  -- removal of the normal component
  let N : (V 1 → V 1) → V 1 → V 1 := fun w y => w y - (fderiv ℝ H y (w y) / fderiv ℝ H y y) • y
  have hNsm : ∀ (w : V 1 → V 1) y, fderiv ℝ H y y ≠ 0 → ContDiffAt ℝ ∞ w y → ContDiffAt ℝ ∞ (N w) y := fun w y h0 hw => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ H) y := (hH.1.fderiv_right (m := ∞) (by simp)).contDiffAt
    exact hw.sub (((h1.clm_apply hw).div (h1.clm_apply contDiffAt_id) h0).smul contDiffAt_id)
  have hN0 : ∀ (w : V 1 → V 1) y, fderiv ℝ H y y ≠ 0 → fderiv ℝ H y (N w y) = 0 := fun w y h0 => by
    simp only [N]; rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, sub_self]
  have hN1 : ∀ (w : V 1 → V 1) y, fderiv ℝ H y (w y) = 0 → N w y = w y := fun w y h0 => by
    simp only [N]; rw [h0, zero_div, zero_smul, sub_zero]
  have hrad : ∀ y₀, H y₀ = 1 → ∀ᶠ y in 𝓝 y₀, fderiv ℝ H y y ≠ 0 := fun y₀ hy => by
    have hc : Continuous fun y => fderiv ℝ H y y := (hH.1.continuous_fderiv (by simp)).clm_apply continuous_id
    exact hc.continuousAt.eventually (isOpen_ne.mem_nhds (hH.2.2 y₀ hy).ne')
  -- the unit speed of `∂_θ C`
  have hCθ : ∀ θ t r, HasDerivAt (fun s => C (s, t, r)) (fderiv ℝ C (θ, t, r) (1, 0, 0)) θ := fun θ t r =>
    HasFDerivAt.comp_hasDerivAt θ (f := fun s : ℝ => ((s, t, r) : ℝ × ℝ × ℝ)) (h.sm.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ _))
  have hC1 : ∀ θ t r, 0 < r → r ≤ ε → ∀ g, Pha H F g (C (θ, t, r)) → fderiv ℝ g (C (θ, t, r)) (fderiv ℝ C (θ, t, r) (1, 0, 0)) = 1 :=
    fun θ t r h1 h2 g hg => hg.curve (hCθ θ t r) rfl (Eventually.of_forall fun s => h.lev _) (hasDerivAt_id' θ)
      (Eventually.of_forall fun s => h.phase _ _ _ h1 h2)
  have hloc : ∀ y₀ : V 1, ∃ U ∈ 𝓝 y₀, ∃ g : V 1 → V 1, ContMDiffOn 𝓘(ℝ, V 1) 𝓘(ℝ, V 1) ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
    intro y₀
    -- it suffices to have eventual smoothness and eventual membership
    suffices hs : ∃ g : V 1 → V 1, (∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ g y) ∧ ∀ᶠ y in 𝓝 y₀, g y ∈ T y by
      obtain ⟨g, h1, h2⟩ := hs
      exact ⟨{y | ContDiffAt ℝ ∞ g y ∧ g y ∈ T y}, h1.and h2, g, fun y hy => (hy.1.contMDiffAt).contMDiffWithinAt, fun y hy => hy.2⟩
    by_cases hy : H y₀ = 1
    swap
    · refine ⟨fun _ => 0, Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
      filter_upwards [hHc.continuousAt.eventually (isOpen_ne.mem_nhds hy)] with y h1
      exact ⟨map_zero _, fun h2 => absurd h2.1 h1, fun θ t r _ _ h2 => absurd (by rw [h2]; exact h.lev _) h1⟩
    by_cases hin : y₀ ∈ Q ∨ ∃ θ t r, 0 < r ∧ r ≤ ε / 2 ∧ y₀ = C (θ, t, r)
    swap
    · -- away from the binding
      have hq : y₀ ∉ Q := fun h => hin (Or.inl h)
      obtain ⟨g, g1, g2, g3⟩ := hph y₀ hy hq
      have hR : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (reeb H) y := by
        have hpos := (ka_reeb_spec H hH y₀ hy).1
        have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
          funext x; rw [ka_liouvilleCLM_apply]
        have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
          rw [hL]; exact ka_liouvilleCLM_contDiff.clm_apply (ka_hamVF_contDiff H hH.1)
        filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hpos)] with y h1
        unfold reeb
        exact (hc.contDiffAt.inv h1.ne').smul (ka_hamVF_contDiff H hH.1).contDiffAt
      have hdg : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y (reeb H y)) y := by
        filter_upwards [g1, hR] with y a1 a2
        exact (a1.fderiv_right (m := ∞) (by simp)).clm_apply a2
      have hdp : ∀ᶠ y in 𝓝 y₀, 0 < fderiv ℝ g y (reeb H y) := hdg.self_of_nhds.continuousAt.eventually (lt_mem_nhds g3)
      refine ⟨N fun y => (fderiv ℝ g y (reeb H y))⁻¹ • reeb H y, ?_, ?_⟩
      · filter_upwards [hrad y₀ hy, hR, hdg, hdp] with y a1 a2 a3 a4
        exact hNsm _ y a1 ((a3.inv a4.ne').smul a2)
      · have hout : ∀ᶠ y in 𝓝 y₀, y ∉ {y | y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r ≤ ε / 2 ∧ y = C (θ, t, r)} :=
          (h.circ hH (by positivity : 0 < ε / 2) (by linarith)).isOpen_compl.mem_nhds hin
        filter_upwards [hrad y₀ hy, hdp, g1, g2.eventually_nhds, hout] with y a1 a2 a3 a4 a5
        refine ⟨hN0 (fun y => (fderiv ℝ g y (reeb H y))⁻¹ • reeb H y) y a1, fun hg g' hg' => ?_, fun θ t r h1 h2 h3 => absurd (Or.inr ⟨θ, t, r, by linarith, h2, h3⟩) a5⟩
        have t1 := (ka_reeb_spec H hH y hg.1).2.2.1
        have t2 : fderiv ℝ H y ((fderiv ℝ g y (reeb H y))⁻¹ • reeb H y) = 0 := by rw [map_smul, t1, smul_zero]
        rw [hN1 (fun y => (fderiv ℝ g y (reeb H y))⁻¹ • reeb H y) y t2, hg'.tan hH hg.1 ⟨a3.differentiableAt (by simp), a4⟩ t2, map_smul, smul_eq_mul, inv_mul_cancel₀ a2.ne']
    rcases (em (∃ θ t r, ε / 4 ≤ r ∧ r ≤ ε / 2 ∧ y₀ = C (θ, t, r))) with hin2 | hin2
    · -- in the collar
      obtain ⟨θ₀, t₀, r₀, h1, h2, rfl⟩ := hin2
      have r0 : 0 < r₀ := by linarith
      obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 hH (by simp) h.sm h.lev (h.dinj θ₀ t₀ r₀ r0 (by linarith))
      have hd : ContDiff ℝ ∞ fun p => fderiv ℝ C p (1, 0, 0) := (h.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      refine ⟨N fun y => fderiv ℝ C (π y) (1, 0, 0), ?_, ?_⟩
      · filter_upwards [hrad _ hy, hπ] with y a1 a2
        exact hNsm _ y a1 (hd.contDiffAt.comp y a2)
      · have hr : ∀ᶠ y in 𝓝 (C (θ₀, t₀, r₀)), 0 < (π y).2.2 ∧ (π y).2.2 < ε := by
          have hc : ContinuousAt (fun y => (π y).2.2) (C (θ₀, t₀, r₀)) := continuousAt_snd.comp (continuousAt_snd.comp hπ.self_of_nhds.continuousAt)
          exact hc.eventually (Ioo_mem_nhds (by change 0 < (π _).2.2; rw [π0]; exact r0) (by change (π _).2.2 < ε; rw [π0]; change r₀ < ε; linarith))
        filter_upwards [hrad _ hy, π1, hr] with y a1 a2 a3
        have t2 : H y = 1 → fderiv ℝ H y (fderiv ℝ C (π y) (1, 0, 0)) = 0 := fun hyS => by
          have := star_tangent hH (h.sm.differentiable (by simp) (π y)).hasFDerivAt h.lev (1, 0, 0)
          rwa [a2 hyS] at this
        refine ⟨hN0 (fun y => fderiv ℝ C (π y) (1, 0, 0)) y a1, fun hg g' hg' => ?_, fun θ t r h3 h4 h5 => ?_⟩
        · rw [hN1 (fun y => fderiv ℝ C (π y) (1, 0, 0)) y (t2 hg.1)]
          have h6 : Pha H F g' (C (π y)) := by rw [a2 hg.1]; exact hg'
          have h7 : fderiv ℝ g' (C (π y)) (fderiv ℝ C (π y) (1, 0, 0)) = 1 := hC1 (π y).1 (π y).2.1 (π y).2.2 a3.1 a3.2.le g' h6
          rwa [a2 hg.1] at h7
        · have hyS : H y = 1 := by rw [h5]; exact h.lev _
          rw [hN1 (fun y => fderiv ℝ C (π y) (1, 0, 0)) y (t2 hyS)]
          exact h.dθ_eq (θ := (π y).1) (t := (π y).2.1) (r := (π y).2.2) a3.1 a3.2.le (by linarith) (by linarith) (by rw [← h5]; exact a2 hyS)
    · -- near the binding
      refine ⟨fun _ => 0, Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
      -- a neighbourhood consisting of points with `r < ε / 4`
      have hnb : ∀ᶠ y in 𝓝 y₀, H y = 1 → y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r < ε / 4 ∧ y = C (θ, t, r) := by
        rcases hin with hq | ⟨θ₀, t₀, r₀, h1, h2, rfl⟩
        · exact h.nhd _ hq _ (by positivity)
        · have h3 : r₀ < ε / 4 := not_le.1 fun h3 => hin2 ⟨θ₀, t₀, r₀, h3, h2, rfl⟩
          obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 hH (by simp) h.sm h.lev (h.dinj θ₀ t₀ r₀ h1 (by linarith))
          have hc : ContinuousAt (fun y => (π y).2.2) (C (θ₀, t₀, r₀)) := continuousAt_snd.comp (continuousAt_snd.comp hπ.self_of_nhds.continuousAt)
          filter_upwards [π1, hc.eventually (Ioo_mem_nhds (by change 0 < (π _).2.2; rw [π0]; exact h1) (by change (π _).2.2 < ε / 4; rw [π0]; exact h3))] with y a1 a2 hyS
          exact Or.inr ⟨(π y).1, (π y).2.1, (π y).2.2, a2.1, a2.2, (a1 hyS).symm⟩
      filter_upwards [hnb] with y h1
      refine ⟨map_zero _, fun hg g' hg' => ?_, fun θ t r h3 h4 h5 => ?_⟩
      · rcases h1 hg.1 with h2 | ⟨θ, t, r, h2, h3, h4⟩
        · exact absurd h2 hg.2.1
        · exact absurd h4 (hg.2.2 θ t r h2 h3)
      · exfalso
        rcases h1 (by rw [h5]; exact h.lev _) with h2 | ⟨θ', t', r', h2, h6, h7⟩
        · rw [h5] at h2; exact h.nQ _ _ _ (by linarith) (by linarith) h2
        · have := (h.inj _ _ _ _ _ _ (by linarith) (by linarith) h2 (by linarith) (h5.symm.trans h7)).1
          linarith
  obtain ⟨W, hW⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V 1) (n := (⊤ : ℕ∞)) hT hloc
  have hWs : ContDiff ℝ ∞ W := W.contMDiff.contDiff
  -- compact support
  have hcS : IsCompact {y : V 1 | H y = 1} := isCompact_energySurface H hH
  obtain ⟨R, hR⟩ := hcS.isBounded.subset_closedBall (0 : V 1)
  let b : ContDiffBump (0 : V 1) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hb : ∀ y, H y = 1 → b y = 1 := fun y hy => b.one_of_mem_closedBall
    (closedBall_subset_closedBall (by change R ≤ |R| + 1; linarith [le_abs_self R]) (hR hy))
  refine ⟨fun y => b y • W y, b.contDiff.smul hWs, ⟨closedBall 0 (|R| + 2), isCompact_closedBall _ _, fun y hy => ?_⟩, fun y => ?_,
    fun y hg g hp => ?_, fun θ t r h1 h2 => ?_⟩
  · have : b y = 0 := b.zero_of_le_dist (by rw [mem_closedBall, not_le] at hy; exact hy.le)
    simp only [this, zero_smul]
  · rw [map_smul, (hW y).1, smul_zero]
  · simp only [hb y hg.1, one_smul]; exact (hW y).2.1 hg g hp
  · simp only [hb _ (h.lev _), one_smul]; exact (hW _).2.2 θ t r h1 h2 rfl

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
variable {H : V 1 → ℝ} {F : V 1 → ℂ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ}
/-- the flow that turns the pages into each other -/
private structure WF (H : V 1 → ℝ) (Q : Set (V 1)) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (ε : ℝ) (Ξ : ℝ → V 1 → V 1) : Prop where
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Ξ p.1 p.2)
  zero : ∀ x, Ξ 0 x = x
  grp : ∀ s t x, Ξ s (Ξ t x) = Ξ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Ξ t) x)
  lev : ∀ t x, H (Ξ t x) = H x
  col : ∀ s θ t r, ε / 4 ≤ r → r ≤ ε / 2 → Ξ s (C (θ, t, r)) = C (θ + s, t, r)
  good : ∀ s y, Good H Q C ε y → Good H Q C ε (Ξ s y)
  phase : ∀ s y, Good H Q C ε y → F (Ξ s y) = cis s * F y

private theorem CC.opn (h : CC H Q e F C κ ε) (hH : IsStrictlyStarShapedLevel H) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) {y₀ : V 1}
    (hy : y₀ ∈ Q ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y₀ = C (θ, t, r)) :
    ∀ᶠ y in 𝓝 y₀, H y = 1 → y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y = C (θ, t, r) := by
  rcases hy with hq | ⟨θ₀, t₀, r₀, h1, h2, rfl⟩
  · exact h.nhd _ hq _ hρ
  · obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 hH (by simp) h.sm h.lev (h.dinj θ₀ t₀ r₀ h1 (by linarith))
    have hc : ContinuousAt (fun y => (π y).2.2) (C (θ₀, t₀, r₀)) := continuousAt_snd.comp (continuousAt_snd.comp hπ.self_of_nhds.continuousAt)
    filter_upwards [π1, hc.eventually (Ioo_mem_nhds (by change 0 < (π _).2.2; rw [π0]; exact h1) (by change (π _).2.2 < ρ; rw [π0]; exact h2))] with y a1 a2 hyS
    exact Or.inr ⟨(π y).1, (π y).2.1, (π y).2.2, a2.1, a2.2, (a1 hyS).symm⟩

private theorem exists_WF (hH : IsStrictlyStarShapedLevel H) (h : CC H Q e F C κ ε)
    (hph : ∀ y, H y = 1 → y ∉ Q → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧ (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = cis (g y')) ∧
      0 < fderiv ℝ g y (reeb H y)) : ∃ Ξ, WF H Q F C ε Ξ := by
  have hε := h.εpos
  obtain ⟨W, hW, ⟨K, hK, hK0⟩, W1, W2, W3⟩ := exists_unit_field hH h hph
  have hcs : HasCompactSupport W := HasCompactSupport.intro hK fun y hy => hK0 y hy
  obtain ⟨L, hL⟩ := hW.lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨B, hB⟩ := hW.continuous.bounded_above_of_compact_support hcs
  obtain ⟨Ξ, X1, X2, X3, X4, X5, X6⟩ := ob_flow hW hL hB
  have hlev : ∀ t x, H (Ξ t x) = H x := fun t x => by
    have hd : ∀ s, HasDerivAt (fun s => H (Ξ s x)) 0 s := fun s =>
      (HasFDerivAt.comp_hasDerivAt s (hH.1.differentiable (by simp) (Ξ s x)).hasFDerivAt (X4 s x)).congr_deriv (W1 _)
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa [X2] using this
  have hcol : ∀ s θ t r, ε / 4 ≤ r → r ≤ ε / 2 → Ξ s (C (θ, t, r)) = C (θ + s, t, r) := fun s θ t r h1 h2 => by
    have := X6 (fun s => C (θ + s, t, r)) (fun s => by
      rw [W3 _ _ _ h1 h2]
      exact HasFDerivAt.comp_hasDerivAt s (f := fun s : ℝ => ((θ + s, t, r) : ℝ × ℝ × ℝ)) (h.sm.differentiable (by simp) _).hasFDerivAt
        (((hasDerivAt_id' s).const_add θ).prodMk (hasDerivAt_const s _))) s
    simp only [add_zero] at this
    exact this.symm
  have hgood : ∀ s y, Good H Q C ε y → Good H Q C ε (Ξ s y) := by
    intro s y hy
    have hyS : ∀ s, H (Ξ s y) = 1 := fun s => by rw [hlev, hy.1]
    let U : Set ℝ := {s | Ξ s y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r < ε / 4 ∧ Ξ s y = C (θ, t, r)}
    have hc : Continuous fun s => Ξ s y := X1.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, y))
    have hUo : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro s hs
      filter_upwards [hc.continuousAt.eventually (h.opn hH (by positivity) (by linarith) hs)] with u hu using hu (hyS u)
    have hU0 : (0 : ℝ) ∉ U := by
      rintro (h1 | ⟨θ, t, r, h1, h2, h3⟩)
      · rw [X2] at h1; exact hy.2.1 h1
      · rw [X2] at h3; exact hy.2.2 _ _ _ h1 h2 h3
    have hUe : U = ∅ := by
      by_contra hne
      have hUc : IsClosed U := by
        rw [← closure_subset_iff_isClosed]
        intro s hs
        have h1 : s ∈ {s | Ξ s y ∈ {y | y ∈ Q ∨ ∃ θ t r, 0 < r ∧ r ≤ ε / 4 ∧ y = C (θ, t, r)}} := by
          refine closure_minimal ?_ ((h.circ hH (by positivity) (by linarith)).preimage hc) hs
          rintro s (h1 | ⟨θ, t, r, h1, h2, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨θ, t, r, h1, h2.le, h3⟩
        rcases h1 with h1 | ⟨θ, t, r, h1, h2, h3⟩
        · exact Or.inl h1
        · rcases h2.lt_or_eq with h2 | h2
          · exact Or.inr ⟨θ, t, r, h1, h2, h3⟩
          · exfalso
            obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
            have h4 : Ξ u y = C (θ + (u - s), t, r) := by
              rw [← hcol _ _ _ _ h2.ge (by linarith), ← h3, X3, sub_add_cancel]
            rcases hu with h5 | ⟨θ', t', r', h5, h6, h7⟩
            · rw [h4] at h5; exact h.nQ _ _ _ h1 (by linarith) h5
            · have := (h.inj _ _ _ _ _ _ h1 (by linarith) h5 (by linarith) (h4.symm.trans h7)).1
              linarith
      have := (show IsClopen U from ⟨hUc, hUo⟩).eq_univ (nonempty_iff_ne_empty.2 hne)
      exact hU0 (this ▸ mem_univ _)
    have h1 : s ∉ U := by rw [hUe]; exact notMem_empty _
    exact ⟨hyS s, fun h2 => h1 (Or.inl h2), fun θ t r h2 h3 h4 => h1 (Or.inr ⟨θ, t, r, h2, h3, h4⟩)⟩
  refine ⟨Ξ, X1, X2, X3, X5, hlev, hcol, hgood, fun s y hy => ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => F (Ξ s y) * cis (-s)) 0 s := by
    intro s
    have h1 := hgood s y hy
    obtain ⟨g, g1, g2, -⟩ := hph _ h1.1 h1.2.1
    have g3 : DifferentiableAt ℝ g (Ξ s y) := g1.self_of_nhds.differentiableAt (by simp)
    have h2 := W2 _ h1 g ⟨g3, g2⟩
    have h3 : HasDerivAt (fun s => g (Ξ s y) + -s) (1 + -1) s :=
      ((g3.hasFDerivAt.comp_hasDerivAt s (X4 s y)).congr_deriv h2).add (hasDerivAt_neg s)
    have h4 := HasDerivAt.scomp s (cis_deriv (g (Ξ s y) + -s)) h3
    rw [add_neg_cancel, zero_smul] at h4
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [(X4 s y).continuousAt.eventually g2] with u hu
    rw [hu (by rw [hlev, hy.1])]
    exact (cis_add _ _).symm
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  simp only [X2, neg_zero, cis_zero, mul_one] at this
  rw [← this, mul_comm, mul_assoc, ← cis_add, neg_add_cancel, cis_zero, mul_one]

/-- points of the end of the section -/
private theorem CC.end_pt (h : CC H Q e F C κ ε) {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ρ ^ κ ≤ ‖z‖) :
    ∃ t r, 0 < r ∧ r ≤ ρ ∧ r = ‖z‖ ^ κ⁻¹ ∧ z = ((r ^ κ : ℝ) : ℂ) * cis t := by
  have h1 : 0 < ‖z‖ := (Real.rpow_pos_of_pos hρ κ).trans_le hz
  obtain ⟨t, ht⟩ := cis_surj (norm_pos_iff.1 h1)
  refine ⟨t, ‖z‖ ^ κ⁻¹, Real.rpow_pos_of_pos h1 _, ?_, rfl, ?_⟩
  · have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hρ κ) hz (inv_nonpos.2 h.κneg.le)
    rwa [← Real.rpow_mul hρ.le, mul_inv_cancel₀ h.κneg.ne, Real.rpow_one] at this
  · rw [← Real.rpow_mul h1.le, inv_mul_cancel₀ h.κneg.ne, Real.rpow_one]; exact ht

private theorem CC.perθn (h : CC H Q e F C κ ε) (n : ℤ) (θ t r : ℝ) : C (θ + n, t, r) = C (θ, t, r) := by
  have p1 : Function.Periodic (fun θ => C (θ, t, r)) 1 := fun θ => h.perθ θ _ _
  have := p1.int_mul n θ
  simpa using this

/-- the part of the section in the collar is its end -/
private theorem CC.sec_col (h : CC H Q e F C κ ε) (S : Sec H Q Φ e) (hF : ∀ y, H y = 1 → y ∉ Q → (F y = 1 ↔ y ∈ range e))
    {z : ℂ} {θ t r : ℝ} (h1 : 0 < r) (h2 : r ≤ ε) (he : e z = C (θ, t, r)) : z = ((r ^ κ : ℝ) : ℂ) * cis t := by
  have h3 := (hF _ (S.mem z) (S.nQ z)).2 (mem_range_self z)
  rw [he, h.phase _ _ _ h1 h2] at h3
  obtain ⟨n, rfl⟩ := cis_eq_one.1 h3
  have h4 := h.perθn n 0 t r
  rw [zero_add] at h4
  rw [h4, h.end1 _ _ h1 h2] at he
  exact S.inj he

private theorem CC.norm_end (h : CC H Q e F C κ ε) {r t : ℝ} (h1 : 0 < r) : ‖((r ^ κ : ℝ) : ℂ) * cis t‖ = r ^ κ := by
  rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h1 _)]

private theorem CC.good_sec (h : CC H Q e F C κ ε) (S : Sec H Q Φ e) (hF : ∀ y, H y = 1 → y ∉ Q → (F y = 1 ↔ y ∈ range e))
    {z : ℂ} (hz : ‖z‖ ≤ (ε / 4) ^ κ) : Good H Q C ε (e z) := by
  refine ⟨S.mem z, S.nQ z, fun θ t r h1 h2 h3 => ?_⟩
  have h4 := h.sec_col S hF h1 (by linarith [h.εpos]) h3
  rw [h4, h.norm_end h1] at hz
  exact absurd hz (not_le.2 (Real.rpow_lt_rpow_of_neg h1 h2 h.κneg))

/-- The monodromy of the page flow is a compactly supported diffeomorphism of the page. -/
private theorem exists_monodromy (S : Sec H Q Φ e) (h : CC H Q e F C κ ε) {Ξ : ℝ → V 1 → V 1} (X : WF H Q F C ε Ξ)
    (hF : ∀ y, H y = 1 → y ∉ Q → (F y = 1 ↔ y ∈ range e)) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ (∀ z, Function.Injective (fderiv ℝ ψ z)) ∧
      (∀ z, (3 * ε / 8) ^ κ ≤ ‖z‖ → ψ z = z) ∧ ∀ z, ‖z‖ ≤ (ε / 4) ^ κ → e (ψ z) = Ξ 1 (e z) := by
  classical
  have hε := h.εpos
  set R7 := (3 * ε / 8) ^ κ with hR7
  set R4 := (ε / 4) ^ κ with hR4
  have hR : R7 < R4 := Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) h.κneg
  -- the flow at integer times fixes the collar part of the section
  have hfix : ∀ (n : ℤ) z, R7 ≤ ‖z‖ → ‖z‖ ≤ R4 → Ξ n (e z) = e z := by
    intro n z h1 h2
    obtain ⟨t, r, h3, h4, -, rfl⟩ := h.end_pt (by positivity : 0 < 3 * ε / 8) h1
    rw [h.norm_end h3] at h2
    have h5 : ε / 4 ≤ r := by
      by_contra hcon
      exact absurd h2 (not_le.2 (Real.rpow_lt_rpow_of_neg h3 (not_le.1 hcon) h.κneg))
    rw [← h.end1 _ _ h3 (by linarith), X.col _ _ _ _ h5 (by linarith)]
    exact h.perθn n 0 t r
  have hex : ∀ (n : ℤ) z, ‖z‖ ≤ R4 → ∃ z', e z' = Ξ n (e z) := by
    intro n z hz
    have h1 := h.good_sec S hF hz
    have h2 := X.good n _ h1
    refine (hF _ h2.1 h2.2.1).1 ?_
    rw [X.phase _ _ h1, cis_int, one_mul]
    exact (hF _ (S.mem z) (S.nQ z)).2 (mem_range_self z)
  let ψ : ℂ → ℂ := fun z => if h : ‖z‖ < R7 then (hex 1 z (by linarith)).choose else z
  have ψ1 : ∀ z, R7 ≤ ‖z‖ → ψ z = z := fun z hz => dif_neg (not_lt.2 hz)
  have ψ2 : ∀ z, ‖z‖ ≤ R4 → e (ψ z) = Ξ 1 (e z) := fun z hz => by
    by_cases h1 : ‖z‖ < R7
    · simp only [ψ, dif_pos h1]
      have := (hex 1 z (by linarith)).choose_spec
      simpa using this
    · rw [ψ1 z (not_lt.1 h1)]
      have := hfix 1 z (not_lt.1 h1) hz
      simpa using this.symm
  -- parameters of images of small points
  have ψ3 : ∀ z w, ‖z‖ < R7 → e w = Ξ 1 (e z) → ‖w‖ < R7 := by
    intro z w hz hw
    by_contra hcon
    have h1 := h.good_sec S hF (hz.le.trans hR.le)
    have h2 := X.good 1 _ h1
    obtain ⟨t, r, h3, h4, -, h5⟩ := h.end_pt (by positivity : 0 < 3 * ε / 8) (not_lt.1 hcon)
    have h6 : ε / 4 ≤ r := by
      by_contra h7
      rw [← hw, h5, ← h.end1 _ _ h3 (by linarith)] at h2
      exact h2.2.2 0 t r h3 (not_le.1 h7) rfl
    have h7 : ‖w‖ ≤ R4 := by
      rw [h5, h.norm_end h3]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h6 h.κneg.le
    have h8 := hfix (-1) w (not_lt.1 hcon) h7
    rw [hw, X.grp] at h8
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_add_cancel, X.zero] at h8
    rw [← hw] at h8
    rw [S.inj h8] at hz
    exact hcon hz
  have eder : ∀ z, Function.Injective (fderiv ℝ e z) := fun z => (injective_iff_map_eq_zero _).2 fun v hv =>
    (S.tr z v 0 (by rw [hv, zero_smul, add_zero])).1
  have hloc : ∀ z, ‖z‖ < R4 → ContDiffAt ℝ ∞ ψ z := by
    intro z hz
    have hball : ∀ᶠ z' in 𝓝 z, ‖z'‖ < R4 := continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
    obtain ⟨ζ, σ, hζ, -, -, -, -, h2⟩ := S.loc (ψ z)
    have h3 : ∀ᶠ w in 𝓝 (ψ z), ζ (e w) = w := by
      have hc : ContinuousAt (fun w : ℂ => ((w, 0) : ℂ × ℝ)) (ψ z) := by fun_prop
      filter_upwards [hc.eventually h2] with w hw
      have := hw.2
      rwa [S.zero] at this
    obtain ⟨N, hN, h4⟩ := S.emb _ _ h3
    have hc : ContDiff ℝ ∞ fun z => Ξ 1 (e z) := X.sm.comp (contDiff_const.prodMk S.esm)
    have hN' : ∀ᶠ z' in 𝓝 z, Ξ 1 (e z') ∈ N := hc.continuous.continuousAt.eventually (by change N ∈ 𝓝 (Ξ 1 (e z)); rw [← ψ2 z hz.le]; exact hN)
    have h5 : ψ =ᶠ[𝓝 z] fun z' => ζ (Ξ 1 (e z')) := by
      filter_upwards [hball, hN'] with z' a1 a2
      rw [← ψ2 z' a1.le] at a2 ⊢
      exact (h4 _ a2).symm
    refine ContDiffAt.congr_of_eventuallyEq ?_ h5
    have : ContDiffAt ℝ ∞ ζ (Ξ 1 (e z)) := by rw [← ψ2 z hz.le]; exact hζ.self_of_nhds
    exact ContDiffAt.comp z (f := fun z => Ξ 1 (e z)) this hc.contDiffAt
  have hout : ∀ z, R7 < ‖z‖ → ψ =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with z' h1 using ψ1 z' (le_of_lt h1)
  refine ⟨ψ, ?_, ⟨?_, fun w => ?_⟩, fun z => ?_, ψ1, ψ2⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_or_ge ‖z‖ R4 with hz | hz
    · exact hloc z hz
    · exact contDiffAt_id.congr_of_eventuallyEq (hout z (by linarith))
  · have key : ∀ z w, ‖z‖ < R7 → ψ z = ψ w → z = w := by
      intro z w hz hzw
      have h1 := ψ2 z (by linarith)
      have h2 : ‖w‖ < R7 := by
        by_contra hcon
        rw [hzw, ψ1 w (not_lt.1 hcon)] at h1
        exact hcon (ψ3 z w hz h1)
      have h3 := ψ2 w (by linarith)
      rw [← hzw, h1] at h3
      have h4 := congrArg (Ξ (-1)) h3
      rw [X.grp, X.grp, neg_add_cancel, X.zero, X.zero] at h4
      exact S.inj h4
    intro z w hzw
    by_cases h1 : ‖z‖ < R7
    · exact key z w h1 hzw
    by_cases h2 : ‖w‖ < R7
    · exact (key w z h2 hzw.symm).symm
    · rwa [ψ1 z (not_lt.1 h1), ψ1 w (not_lt.1 h2)] at hzw
  · by_cases h1 : R7 ≤ ‖w‖
    · exact ⟨w, ψ1 w h1⟩
    · have h1' := not_le.1 h1
      obtain ⟨z, hz⟩ := hex (-1) w (by linarith)
      have hzw : e w = Ξ 1 (e z) := by
        rw [hz, X.grp]; simp [X.zero]
      have h2 : ‖z‖ < R7 := by
        by_contra hcon
        obtain ⟨t, r, h3, h4, -, h5⟩ := h.end_pt (by positivity : 0 < 3 * ε / 8) (not_lt.1 hcon)
        have hg := X.good (-1 : ℤ) _ (h.good_sec S hF (h1'.le.trans hR.le))
        have h6 : ε / 4 ≤ r := by
          by_contra h7
          rw [← hz, h5, ← h.end1 _ _ h3 (by linarith)] at hg
          exact hg.2.2 0 t r h3 (not_le.1 h7) rfl
        have h7 : ‖z‖ ≤ R4 := by
          rw [h5, h.norm_end h3]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h6 h.κneg.le
        have h8 := hfix 1 z (not_lt.1 hcon) h7
        rw [Int.cast_one, ← hzw] at h8
        rw [S.inj h8] at h1'
        exact hcon h1'
      exact ⟨z, S.inj ((ψ2 z (by linarith)).trans hzw.symm)⟩
  · rcases lt_or_ge ‖z‖ R4 with hz | hz
    · have a1 := (((S.esm.differentiable (by simp)) (ψ z)).hasFDerivAt).comp z ((hloc z hz).differentiableAt (by simp)).hasFDerivAt
      have a2 : HasFDerivAt (fun z => Ξ 1 (e z)) ((fderiv ℝ (Ξ 1) (e z)).comp (fderiv ℝ e z)) z :=
        HasFDerivAt.comp z (((X.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (e z)).hasFDerivAt : HasFDerivAt (Ξ 1) _ (e z))
          ((S.esm.differentiable (by simp)) z).hasFDerivAt
      have a3 : (e ∘ ψ) =ᶠ[𝓝 z] fun z => Ξ 1 (e z) := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with z' h1 using ψ2 z' (le_of_lt h1)
      have a4 := a1.unique (a2.congr_of_eventuallyEq a3)
      have a5 : Function.Injective ((fderiv ℝ (Ξ 1) (e z)).comp (fderiv ℝ e z)) := (X.dinj 1 (e z)).comp (eder z)
      rw [← a4] at a5
      exact Function.Injective.of_comp (f := fderiv ℝ e (ψ z)) a5
    · rw [(hout z (by linarith)).fderiv_eq, fderiv_id]; exact Function.injective_id

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- smooth polar coordinates `w = r ^ κ cis t` near a nonzero point -/
private theorem ob_polar {κ : ℝ} (hκ : κ < 0) {w₀ : ℂ} (hw : w₀ ≠ 0) {t₀ : ℝ} (ht : w₀ = (‖w₀‖ : ℂ) * cis t₀) :
    ∃ T : ℂ → ℝ, ContDiffAt ℝ ∞ T w₀ ∧ T w₀ = t₀ ∧ (∀ᶠ w in 𝓝 w₀, w = (‖w‖ : ℂ) * cis (T w)) ∧
      ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ κ⁻¹) w₀ ∧
      Function.Injective (fderiv ℝ (fun w => (T w, ‖w‖ ^ κ⁻¹)) w₀) := by
  have hsl : w₀ / w₀ ∈ Complex.slitPlane := by rw [div_self hw]; exact Complex.one_mem_slitPlane
  let T : ℂ → ℝ := fun w => t₀ + (Complex.log (w / w₀)).im / (2 * Real.pi)
  have hdiv : ContDiff ℝ ∞ fun w : ℂ => w / w₀ := contDiff_id.div_const _
  have hT : ContDiffAt ℝ ∞ T w₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / w₀)) w₀ :=
      ContDiffAt.comp w₀ (g := Complex.log) (f := fun w : ℂ => w / w₀) ((Complex.contDiffAt_log hsl).restrict_scalars ℝ) hdiv.contDiffAt
    exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp w₀ h1).div_const _)
  have hT0 : T w₀ = t₀ := by simp only [T]; rw [div_self hw]; simp
  have hT1 : ∀ᶠ w in 𝓝 w₀, w = (‖w‖ : ℂ) * cis (T w) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w h1
    have h2 : w / w₀ ≠ 0 := div_ne_zero h1 hw
    have h3 : cis (T w) = cis t₀ * Complex.exp ((Complex.log (w / w₀)).im * Complex.I) := by
      simp only [T, cis_add]
      congr 1
      simp only [cis]; congr 3
      field_simp [Real.pi_ne_zero]
    have h4 : w / w₀ = (‖w / w₀‖ : ℂ) * Complex.exp ((Complex.log (w / w₀)).im * Complex.I) := by
      rw [Complex.log_im]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    have h5 : w = w₀ * (w / w₀) := by field_simp
    have h6 : ‖w‖ = ‖w₀‖ * ‖w / w₀‖ := by rw [← norm_mul, ← h5]
    set E := Complex.exp ((Complex.log (w / w₀)).im * Complex.I)
    calc w = w₀ * (w / w₀) := h5
      _ = w₀ * ((‖w / w₀‖ : ℂ) * E) := by rw [← h4]
      _ = ((‖w₀‖ : ℂ) * cis t₀) * ((‖w / w₀‖ : ℂ) * E) := by rw [← ht]
      _ = (‖w‖ : ℂ) * cis (T w) := by rw [h3, h6]; push_cast; ring
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ κ⁻¹) w₀ :=
    ContDiffAt.rpow_const_of_ne (contDiffAt_norm ℝ hw) (norm_ne_zero_iff.2 hw)
  refine ⟨T, hT, hT0, hT1, hn, ?_⟩
  have hd : HasFDerivAt (fun w => (T w, ‖w‖ ^ κ⁻¹)) (fderiv ℝ (fun w => (T w, ‖w‖ ^ κ⁻¹)) w₀) w₀ :=
    ((hT.prodMk hn).differentiableAt (by simp)).hasFDerivAt
  let J : ℝ × ℝ → ℂ := fun q => ((q.2 ^ κ : ℝ) : ℂ) * cis q.1
  have hr : ‖w₀‖ ^ κ⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hw) _).ne'
  have hJ : DifferentiableAt ℝ J (T w₀, ‖w₀‖ ^ κ⁻¹) := by
    have a1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.2 ^ κ) (T w₀, ‖w₀‖ ^ κ⁻¹) := differentiableAt_snd.rpow_const (Or.inl hr)
    have a2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => cis q.1) (T w₀, ‖w₀‖ ^ κ⁻¹) := ((cis_smooth.differentiable (by simp)).comp differentiable_fst) _
    exact (Complex.ofRealCLM.differentiableAt.comp _ a1).mul a2
  have h1 := HasFDerivAt.comp w₀ (g := J) (f := fun w => (T w, ‖w‖ ^ κ⁻¹)) hJ.hasFDerivAt hd
  have h2 : (J ∘ fun w => (T w, ‖w‖ ^ κ⁻¹)) =ᶠ[𝓝 w₀] id := by
    filter_upwards [hT1] with w h3
    simp only [J, Function.comp, id]
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hκ.ne, Real.rpow_one]; exact h3.symm
  have h3 := h1.unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq h2)
  refine Function.Injective.of_comp (f := fderiv ℝ J (T w₀, ‖w₀‖ ^ κ⁻¹)) ?_
  rw [← ContinuousLinearMap.coe_comp', h3]
  exact Function.injective_id

variable {H : V 1 → ℝ} {F : V 1 → ℂ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ}
/-- the pages, parametrized by the plane -/
private structure PP (H : V 1 → ℝ) (Q : Set (V 1)) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ : ℝ) (P : ℝ × ℂ → V 1) (r₀ : ℝ) : Prop where
  r0 : 0 < r₀
  sm : ContDiff ℝ ∞ P
  per : ∀ θ z, P (θ + 1, z) = P (θ, z)
  lev : ∀ p, H (P p) = 1
  nQ : ∀ p, P p ∉ Q
  phase : ∀ θ z, F (P (θ, z)) = cis θ
  inj : ∀ θ, Function.Injective fun z => P (θ, z)
  surj : ∀ θ y, H y = 1 → y ∉ Q → F y = cis θ → ∃ z, P (θ, z) = y
  dinj : ∀ θ z, Function.Injective (fderiv ℝ (fun z => P (θ, z)) z)
  endd : ∀ θ t r, 0 < r → r ≤ r₀ → P (θ, ((r ^ κ : ℝ) : ℂ) * cis t) = C (θ, t, r)

private theorem CC.pertn (h : CC H Q e F C κ ε) (n : ℤ) (θ t r : ℝ) : C (θ, t + n, r) = C (θ, t, r) := by
  have p1 : Function.Periodic (fun t => C (θ, t, r)) 1 := fun t => h.pert _ t _
  have := p1.int_mul n t
  simpa using this

private theorem exists_PP (S : Sec H Q Φ e) (h : CC H Q e F C κ ε) {Ξ : ℝ → V 1 → V 1} (X : WF H Q F C ε Ξ)
    (hF : ∀ y, H y = 1 → y ∉ Q → (F y = 1 ↔ y ∈ range e)) : ∃ P r₀, r₀ ≤ ε ∧ PP H Q F C κ P r₀ := by
  classical
  have hε := h.εpos
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := exists_monodromy S h X hF
  obtain ⟨G, M, G1, G2, G3, G4, G5⟩ := ob_isotopy_periodic p1 p2 p3 p4
  set R7 := (3 * ε / 8) ^ κ with hR7
  set R4 := (ε / 4) ^ κ with hR4
  have hR : R7 < R4 := Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) h.κneg
  have hR70 : 0 < R7 := Real.rpow_pos_of_pos (by positivity) _
  -- the collar formula
  let D : ℝ → ℂ → V 1 := fun θ w => C (θ, w.arg / (2 * Real.pi), ‖w‖ ^ κ⁻¹)
  have hD : ∀ θ t r, 0 < r → D θ (((r ^ κ : ℝ) : ℂ) * cis t) = C (θ, t, r) := by
    intro θ t r hr
    set w := ((r ^ κ : ℝ) : ℂ) * cis t with hw
    have h1 : ‖w‖ = r ^ κ := h.norm_end hr
    have h2 : 0 < r ^ κ := Real.rpow_pos_of_pos hr _
    have h3 : ‖w‖ ^ κ⁻¹ = r := by rw [h1, ← Real.rpow_mul hr.le, mul_inv_cancel₀ h.κneg.ne, Real.rpow_one]
    have h4 : cis (w.arg / (2 * Real.pi)) = cis t := by
      have h5 : w = (‖w‖ : ℂ) * cis (w.arg / (2 * Real.pi)) := by
        have : 2 * Real.pi * (w.arg / (2 * Real.pi)) = w.arg := by field_simp
        rw [cis, this]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
      rw [h1] at h5
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2.ne') (h5.symm.trans hw)
    obtain ⟨n, hn⟩ := cis_eq h4
    simp only [D]
    rw [h3, hn, h.pertn]
  let Λ : ℝ → ℂ → V 1 := fun θ w => if ‖w‖ < R7 then Ξ θ (e w) else D θ w
  have Λ2 : ∀ θ w, R7 ≤ ‖w‖ → Λ θ w = D θ w := fun θ w hw => if_neg (not_lt.2 hw)
  have Λ1 : ∀ θ w, ‖w‖ ≤ R4 → Λ θ w = Ξ θ (e w) := by
    intro θ w hw
    by_cases h1 : ‖w‖ < R7
    · exact if_pos h1
    · rw [Λ2 _ _ (not_lt.1 h1)]
      obtain ⟨t, r, h3, h4, -, rfl⟩ := h.end_pt (by positivity : 0 < 3 * ε / 8) (not_lt.1 h1)
      rw [h.norm_end h3] at hw
      have h5 : ε / 4 ≤ r := by
        by_contra hcon
        exact absurd hw (not_le.2 (Real.rpow_lt_rpow_of_neg h3 (not_le.1 hcon) h.κneg))
      rw [hD _ _ _ h3, ← h.end1 _ _ h3 (by linarith), X.col _ _ _ _ h5 (by linarith), zero_add]
  have Λ3 : ∀ θ t r, 0 < r → r ≤ 3 * ε / 8 → Λ θ (((r ^ κ : ℝ) : ℂ) * cis t) = C (θ, t, r) := fun θ t r h1 h2 => by
    rw [Λ2 _ _ (by rw [h.norm_end h1]; exact Real.rpow_le_rpow_of_nonpos h1 h2 h.κneg.le), hD _ _ _ h1]
  have Λg : ∀ θ w, ‖w‖ ≤ R4 → Good H Q C ε (Λ θ w) := fun θ w hw => by rw [Λ1 _ _ hw]; exact X.good _ _ (h.good_sec S hF hw)
  -- dichotomy
  have dich : ∀ w : ℂ, ‖w‖ ≤ R4 ∨ ∃ t r, 0 < r ∧ r < ε / 4 ∧ w = ((r ^ κ : ℝ) : ℂ) * cis t := by
    intro w
    rcases le_or_gt ‖w‖ R4 with h1 | h1
    · exact Or.inl h1
    · obtain ⟨t, r, h3, h4, -, h5⟩ := h.end_pt (by positivity : 0 < ε / 4) h1.le
      refine Or.inr ⟨t, r, h3, h4.lt_of_ne fun h6 => ?_, h5⟩
      rw [h5, h.norm_end h3, h6] at h1; exact lt_irrefl _ h1
  have Λlev : ∀ θ w, H (Λ θ w) = 1 ∧ Λ θ w ∉ Q ∧ F (Λ θ w) = cis θ := by
    intro θ w
    rcases dich w with h1 | ⟨t, r, h1, h2, rfl⟩
    · have hg := Λg θ w h1
      refine ⟨hg.1, hg.2.1, ?_⟩
      rw [Λ1 _ _ h1, X.phase _ _ (h.good_sec S hF h1), (hF _ (S.mem w) (S.nQ w)).2 (mem_range_self w), mul_one]
    · rw [Λ3 _ _ _ h1 (by linarith)]
      exact ⟨h.lev _, h.nQ _ _ _ h1 (by linarith), h.phase _ _ _ h1 (by linarith)⟩
  have Λinj : ∀ θ, Function.Injective (Λ θ) := by
    intro θ w w' he
    rcases dich w with h1 | ⟨t, r, h1, h2, h3⟩ <;> rcases dich w' with h1' | ⟨t', r', h1', h2', h3'⟩
    · rw [Λ1 _ _ h1, Λ1 _ _ h1'] at he
      have := congrArg (Ξ (-θ)) he
      rw [X.grp, X.grp, neg_add_cancel, X.zero, X.zero] at this
      exact S.inj this
    · exfalso
      have := Λg θ w h1
      rw [he, h3', Λ3 _ _ _ h1' (by linarith)] at this
      exact this.2.2 _ _ _ h1' h2' rfl
    · exfalso
      have := Λg θ w' h1'
      rw [← he, h3, Λ3 _ _ _ h1 (by linarith)] at this
      exact this.2.2 _ _ _ h1 h2 rfl
    · rw [h3, h3', Λ3 _ _ _ h1 (by linarith), Λ3 _ _ _ h1' (by linarith)] at he
      obtain ⟨a1, ⟨n, a2⟩, -⟩ := h.inj _ _ _ _ _ _ h1 (by linarith) h1' (by linarith) he
      rw [h3, h3', ← a1, a2, cis_add, cis_int, mul_one]
  have Λsurj : ∀ θ y, H y = 1 → y ∉ Q → F y = cis θ → ∃ w, Λ θ w = y := by
    intro θ y h1 h2 h3
    by_cases hg : Good H Q C ε y
    · have g1 := X.good (-θ) _ hg
      have g2 : F (Ξ (-θ) y) = 1 := by rw [X.phase _ _ hg, h3, ← cis_add, neg_add_cancel, cis_zero]
      obtain ⟨w, hw⟩ := (hF _ g1.1 g1.2.1).1 g2
      refine ⟨w, ?_⟩
      rcases dich w with h4 | ⟨t, r, h4, h5, h6⟩
      · rw [Λ1 _ _ h4, hw, X.grp, add_neg_cancel, X.zero]
      · exfalso
        rw [← hw, h6, ← h.end1 _ _ h4 (by linarith)] at g1
        exact g1.2.2 _ _ _ h4 h5 rfl
    · have : ∃ θ' t r, 0 < r ∧ r < ε / 4 ∧ y = C (θ', t, r) := by
        by_contra hcon
        push Not at hcon
        exact hg ⟨h1, h2, hcon⟩
      obtain ⟨θ', t, r, h4, h5, rfl⟩ := this
      rw [h.phase _ _ _ h4 (by linarith)] at h3
      obtain ⟨n, hn⟩ := cis_eq h3
      exact ⟨_, by rw [Λ3 _ _ _ h4 (by linarith), hn, h.perθn]⟩
  -- smoothness of the collar formula
  have Dloc : ∀ θ₀ w₀, w₀ ≠ 0 → ∃ T : ℂ → ℝ, ContDiffAt ℝ ∞ (fun w : ℂ => (T w, ‖w‖ ^ κ⁻¹)) w₀ ∧
      Function.Injective (fderiv ℝ (fun w => (T w, ‖w‖ ^ κ⁻¹)) w₀) ∧
      ∀ᶠ q : ℝ × ℂ in 𝓝 (θ₀, w₀), D q.1 q.2 = C (q.1, T q.2, ‖q.2‖ ^ κ⁻¹) := by
    intro θ₀ w₀ hw
    obtain ⟨t₀, ht⟩ := cis_surj hw
    obtain ⟨T, T1, -, T3, T4, T5⟩ := ob_polar h.κneg hw ht
    refine ⟨T, T1.prodMk T4, T5, ?_⟩
    filter_upwards [continuousAt_snd.eventually T3, continuousAt_snd.eventually (isOpen_ne.mem_nhds hw)] with q a1 a2
    have h1 : 0 < ‖q.2‖ := norm_pos_iff.2 a2
    have h2 : q.2 = (((‖q.2‖ ^ κ⁻¹) ^ κ : ℝ) : ℂ) * cis (T q.2) := by
      rw [← Real.rpow_mul h1.le, inv_mul_cancel₀ h.κneg.ne, Real.rpow_one]; exact a1
    conv_lhs => rw [h2]
    exact hD _ _ _ (Real.rpow_pos_of_pos h1 _)
  have e1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => Ξ q.1 (e q.2) := X.sm.comp (contDiff_fst.prodMk (S.esm.comp contDiff_snd))
  have o1 : ∀ θ₀ w₀, ‖w₀‖ < R4 → ∀ᶠ q : ℝ × ℂ in 𝓝 (θ₀, w₀), Λ q.1 q.2 = Ξ q.1 (e q.2) := fun θ₀ w₀ hw => by
    have hc : ContinuousAt (fun q : ℝ × ℂ => ‖q.2‖) (θ₀, w₀) := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds hw)] with q hq using Λ1 _ _ (le_of_lt hq)
  have o2 : ∀ θ₀ w₀, R7 < ‖w₀‖ → ∀ᶠ q : ℝ × ℂ in 𝓝 (θ₀, w₀), Λ q.1 q.2 = D q.1 q.2 := fun θ₀ w₀ hw => by
    have hc : ContinuousAt (fun q : ℝ × ℂ => ‖q.2‖) (θ₀, w₀) := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hw)] with q hq using Λ2 _ _ (le_of_lt hq)
  have Λsm : ContDiff ℝ ∞ fun q : ℝ × ℂ => Λ q.1 q.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨θ, w⟩
    rcases lt_or_ge ‖w‖ R4 with hw | hw
    · exact e1.contDiffAt.congr_of_eventuallyEq (o1 θ w hw)
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      obtain ⟨T, T1, -, T3⟩ := Dloc θ w hw0
      have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => C (q.1, T q.2, ‖q.2‖ ^ κ⁻¹)) (θ, w) :=
        h.sm.contDiffAt.comp (θ, w) (contDiffAt_fst.prodMk (ContDiffAt.comp (θ, w) (g := fun w : ℂ => (T w, ‖w‖ ^ κ⁻¹)) (f := Prod.snd) T1 contDiffAt_snd))
      exact a1.congr_of_eventuallyEq ((o2 θ w (by linarith)).and T3 |>.mono fun q hq => hq.1.trans hq.2)
  have Λdinj : ∀ θ w, Function.Injective (fderiv ℝ (Λ θ) w) := by
    intro θ w
    have hc : ContinuousAt (fun w : ℂ => ((θ, w) : ℝ × ℂ)) w := by fun_prop
    rcases lt_or_ge ‖w‖ R4 with hw | hw
    · have a1 : Λ θ =ᶠ[𝓝 w] fun w => Ξ θ (e w) := hc.eventually (o1 θ w hw)
      have a2 : HasFDerivAt (fun w => Ξ θ (e w)) ((fderiv ℝ (Ξ θ) (e w)).comp (fderiv ℝ e w)) w :=
        HasFDerivAt.comp w (((X.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (e w)).hasFDerivAt : HasFDerivAt (Ξ θ) _ (e w))
          ((S.esm.differentiable (by simp)) w).hasFDerivAt
      have a3 : Function.Injective (fderiv ℝ e w) := (injective_iff_map_eq_zero _).2 fun v hv =>
        (S.tr w v 0 (by rw [hv, zero_smul, add_zero])).1
      rw [a1.fderiv_eq, a2.fderiv]
      exact (X.dinj θ (e w)).comp a3
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      obtain ⟨T, T1, T2, T3⟩ := Dloc θ w hw0
      have a1 : Λ θ =ᶠ[𝓝 w] fun w => C (θ, T w, ‖w‖ ^ κ⁻¹) := hc.eventually ((o2 θ w (by linarith)).and T3 |>.mono fun q hq => hq.1.trans hq.2)
      have hrr : |‖w‖ ^ κ⁻¹| ≤ ε := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hw0) _)]
        obtain ⟨t, r, h3, h4, h5, -⟩ := h.end_pt (by positivity : 0 < ε / 4) hw
        rw [← h5]; linarith
      have a3 : HasFDerivAt (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (T w, ‖w‖ ^ κ⁻¹)) (T w, ‖w‖ ^ κ⁻¹) :=
        ((h.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
      have a2 := HasFDerivAt.comp w (f := fun w : ℂ => (T w, ‖w‖ ^ κ⁻¹)) a3 (T1.differentiableAt (by simp)).hasFDerivAt
      have a2' : HasFDerivAt (fun w => C (θ, T w, ‖w‖ ^ κ⁻¹)) _ w := a2
      rw [a1.fderiv_eq, a2'.fderiv]
      exact (h.dinj0 θ _ _ hrr).comp T2
  have Λper : ∀ θ w, Λ (θ + 1) w = Λ θ (ψ w) := by
    intro θ w
    rcases le_or_gt R7 ‖w‖ with h1 | h1
    · rw [p4 w h1, Λ2 _ _ h1, Λ2 _ _ h1]; exact h.perθ _ _ _
    · have h2 : ‖ψ w‖ ≤ R4 := by
        by_contra hcon
        have h3 := p4 (ψ w) (by linarith)
        rw [p2.1 h3] at hcon; linarith
      rw [Λ1 _ _ (by linarith), Λ1 _ _ h2, p5 w (by linarith), X.grp]
  have hκinv : ∀ r : ℝ, 0 < r → (r ^ κ) ^ κ⁻¹ = r := fun r hr => by rw [← Real.rpow_mul hr.le, mul_inv_cancel₀ h.κneg.ne, Real.rpow_one]
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨fun q => Λ q.1 (G q), min (3 * ε / 8) (max M 1 ^ κ⁻¹), (min_le_left _ _).trans (by linarith), lt_min (by positivity) (Real.rpow_pos_of_pos hm _),
    Λsm.comp (contDiff_fst.prodMk G1), fun θ z => ?_, fun p => (Λlev _ _).1, fun p => (Λlev _ _).2.1, fun θ z => (Λlev _ _).2.2,
    fun θ => (Λinj θ).comp (G5 θ).1.1, fun θ y h1 h2 h3 => ?_, fun θ z => ?_, fun θ t r h1 h2 => ?_⟩
  · change Λ (θ + 1) (G (θ + 1, z)) = Λ θ (G (θ, z))
    rw [Λper, G4]
  · obtain ⟨w, hw⟩ := Λsurj θ y h1 h2 h3
    obtain ⟨z, hz⟩ := (G5 θ).1.2 w
    exact ⟨z, by change Λ θ (G (θ, z)) = y; rw [← hw, ← hz]⟩
  · have a1 : HasFDerivAt (Λ θ) (fderiv ℝ (Λ θ) (G (θ, z))) (G (θ, z)) :=
      ((Λsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
    have a2 : HasFDerivAt (fun z => G (θ, z)) (fderiv ℝ (fun z => G (θ, z)) z) z :=
      ((G1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
    have a3 : HasFDerivAt (fun z => Λ θ (G (θ, z))) _ z := HasFDerivAt.comp z (f := fun z => G (θ, z)) a1 a2
    rw [a3.fderiv]
    exact (Λdinj _ _).comp ((G5 θ).2 z)
  · have h3 : M ≤ ‖((r ^ κ : ℝ) : ℂ) * cis t‖ := by
      rw [h.norm_end h1]
      have h4 := Real.rpow_le_rpow_of_nonpos h1 (h2.trans (min_le_right _ _)) h.κneg.le
      rw [← Real.rpow_mul hm.le, inv_mul_cancel₀ h.κneg.ne, Real.rpow_one] at h4
      exact (le_max_left _ _).trans h4
    change Λ θ (G (θ, _)) = _
    rw [G2 _ _ h3, Λ3 _ _ _ h1 (h2.trans (min_le_left _ _))]

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
variable {H : V 1 → ℝ} {F : V 1 → ℂ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ}
/-- pages parametrized by the closed disk, `c` is the common boundary -/
private structure DP (H : V 1 → ℝ) (Q : Set (V 1)) (F : V 1 → ℂ) (c : ℝ → V 1) (p : ℝ × ℂ → V 1) : Prop where
  sm : ContDiff ℝ ∞ p
  per : ∀ θ z, p (θ + 1, z) = p (θ, z)
  lev : ∀ q, H (p q) = 1
  bd : ∀ θ t, p (θ, cis t) = c t
  inj : ∀ θ, InjOn (fun z => p (θ, z)) (closedBall 0 1)
  dinj : ∀ θ z, ‖z‖ ≤ 1 → Function.Injective (fderiv ℝ (fun z => p (θ, z)) z)
  nQ : ∀ θ z, ‖z‖ < 1 → p (θ, z) ∉ Q
  phase : ∀ θ z, ‖z‖ < 1 → F (p (θ, z)) = cis θ
  surj : ∀ θ y, H y = 1 → y ∉ Q → F y = cis θ → ∃ z, ‖z‖ < 1 ∧ p (θ, z) = y

/-- the disk onto the plane -/
private noncomputable def km (κ : ℝ) (u : ℂ) : ℂ := (1 - ‖u‖ ^ 2) ^ κ • u

private theorem km_norm {κ : ℝ} {u : ℂ} (hu : ‖u‖ < 1) : ‖km κ u‖ = (1 - ‖u‖ ^ 2) ^ κ * ‖u‖ := by
  have : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  rw [km, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos this _)]

private theorem km_smooth {κ : ℝ} {u : ℂ} (hu : ‖u‖ < 1) : ContDiffAt ℝ ∞ (km κ) u := by
  have : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.rpow_const_of_ne this.ne').smul contDiffAt_id

private theorem km_dinj {κ : ℝ} (hκ : κ < 0) {u : ℂ} (hu : ‖u‖ < 1) : Function.Injective (fderiv ℝ (km κ) u) := by
  have h0 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1 : HasFDerivAt (fun u : ℂ => 1 - ‖u‖ ^ 2) (-(2 • innerSL ℝ u)) u := by
    simpa using ((hasStrictFDerivAt_norm_sq u).hasFDerivAt).const_sub (1 : ℝ)
  have h2 := (h1.rpow_const (p := κ) (Or.inl h0.ne')).smul (hasFDerivAt_id (𝕜 := ℝ) u)
  have h3 : HasFDerivAt (km κ) _ u := h2
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [h3.fderiv] at hv
  have h4 := congrArg (fun w => inner ℝ v w) hv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply,
    innerSL_apply_apply, inner_add_right, inner_zero_right, inner_smul_right, ContinuousLinearMap.id_apply, id, real_inner_self_eq_norm_sq, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.coe_id', real_inner_comm u v] at h4
  have h5 := Real.rpow_pos_of_pos h0 κ
  have h6 := Real.rpow_pos_of_pos h0 (κ - 1)
  have h7 : 0 ≤ (-κ) * (1 - ‖u‖ ^ 2) ^ (κ - 1) * (inner ℝ u v) ^ 2 := by
    have : 0 < -κ := by linarith
    positivity
  have h8 : (1 - ‖u‖ ^ 2) ^ κ * ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have h9 : ‖v‖ ^ 2 ≤ 0 := by by_contra hc; push Not at hc; nlinarith [mul_pos h5 hc]
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h9 (sq_nonneg _)))

private theorem km_strict {κ : ℝ} (hκ : κ < 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    (1 - a ^ 2) ^ κ * a < (1 - b ^ 2) ^ κ * b := by
  have h1 : 0 < 1 - b ^ 2 := by nlinarith
  have h2 : 1 - b ^ 2 ≤ 1 - a ^ 2 := by nlinarith
  have h3 := Real.rpow_le_rpow_of_nonpos h1 h2 hκ.le
  have h4 := Real.rpow_pos_of_pos h1 κ
  exact (mul_le_mul_of_nonneg_right h3 ha).trans_lt (mul_lt_mul_of_pos_left hab h4)

private theorem km_inj {κ : ℝ} (hκ : κ < 0) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : km κ u = km κ v) : u = v := by
  have h1 := congrArg norm h
  rw [km_norm hu, km_norm hv] at h1
  have h2 : ‖u‖ = ‖v‖ := by
    rcases lt_trichotomy ‖u‖ ‖v‖ with h3 | h3 | h3
    · exact absurd h1 (km_strict hκ (norm_nonneg _) h3 hv).ne
    · exact h3
    · exact absurd h1 (km_strict hκ (norm_nonneg _) h3 hu).ne'
  have h0 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [km, km, h2] at h
  exact smul_right_injective ℂ (Real.rpow_pos_of_pos h0 κ).ne' h

private theorem km_surj {κ : ℝ} (hκ : κ < 0) (z : ℂ) : ∃ u, ‖u‖ < 1 ∧ km κ u = z := by
  -- radius
  have hr : ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ (1 - ρ ^ 2) ^ κ * ρ = ‖z‖ := by
    have ht : Tendsto (fun ρ : ℝ => (1 - ρ ^ 2) ^ κ * ρ) (𝓝[<] 1) atTop := by
      have a1 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) := Continuous.tendsto (by fun_prop) 1
          rw [one_pow, sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ h
          change 0 < 1 - ρ ^ 2; nlinarith [h.1, h.2]
      have a2 := (tendsto_rpow_neg_nhdsGT_zero hκ).comp a1
      exact a2.atTop_mul_pos one_pos (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨b, hb1, hb2⟩ := ((ht.eventually_ge_atTop ‖z‖).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    have hc : ContinuousOn (fun ρ : ℝ => (1 - ρ ^ 2) ^ κ * ρ) (Icc 0 b) := by
      refine ContinuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun ρ h => Or.inl ?_) continuousOn_id
      nlinarith [h.1, h.2, hb2.1, hb2.2]
    obtain ⟨ρ, h1, h2⟩ := intermediate_value_Icc hb2.1.le hc (show ‖z‖ ∈ Icc _ _ from ⟨by simp, hb1⟩)
    exact ⟨ρ, h1.1, h1.2.trans_lt hb2.2, h2⟩
  obtain ⟨ρ, h1, h2, h3⟩ := hr
  have h0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have h4 := Real.rpow_pos_of_pos h0 κ
  have h5 : ‖((1 - ρ ^ 2) ^ κ)⁻¹ • z‖ = ρ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h4, ← h3, inv_mul_cancel_left₀ h4.ne']
  refine ⟨((1 - ρ ^ 2) ^ κ)⁻¹ • z, by rw [h5]; exact h2, ?_⟩
  rw [km, h5, smul_smul, mul_inv_cancel₀ h4.ne', one_smul]

private theorem exists_DP (h : CC H Q e F C κ ε) {P : ℝ × ℂ → V 1} {r₀ : ℝ} (hr : r₀ ≤ ε) (hP : PP H Q F C κ P r₀) :
    ∃ p, DP H Q F (fun t => C (0, t, 0)) p := by
  classical
  have hκ := h.κneg
  have hr0 := hP.r0
  let R : ℂ → ℝ := fun u => (1 - ‖u‖ ^ 2) * ‖u‖ ^ κ⁻¹
  -- radius beyond which the collar formula holds
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s, ρ ≤ s → s < 1 → (1 - s ^ 2) * s ^ κ⁻¹ ≤ r₀ := by
    have hc : ContinuousAt (fun s : ℝ => (1 - s ^ 2) * s ^ κ⁻¹) 1 :=
      ContinuousAt.mul (by fun_prop) (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero))
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), (1 - s ^ 2) * s ^ κ⁻¹ < r₀ := hc.eventually (gt_mem_nhds (by simpa using hr0))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith), fun s hs hs1 => (h2 ?_).le⟩
    have := (le_max_right _ _).trans hs
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  let D : ℝ → ℂ → V 1 := fun θ u => C (θ, u.arg / (2 * Real.pi), R u)
  have hD : ∀ θ u t, u ≠ 0 → u = (‖u‖ : ℂ) * cis t → D θ u = C (θ, t, R u) := by
    intro θ u t hu ht
    have h1 : cis (u.arg / (2 * Real.pi)) = cis t := by
      have h5 : u = (‖u‖ : ℂ) * cis (u.arg / (2 * Real.pi)) := by
        have : 2 * Real.pi * (u.arg / (2 * Real.pi)) = u.arg := by field_simp
        rw [cis, this]; exact (Complex.norm_mul_exp_arg_mul_I u).symm
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)) (h5.symm.trans ht)
    obtain ⟨n, hn⟩ := cis_eq h1
    simp only [D]; rw [hn, h.pertn]
  have hPD : ∀ θ u, ρ ≤ ‖u‖ → ‖u‖ < 1 → P (θ, km κ u) = D θ u := by
    intro θ u h1 h2
    have hu : 0 < ‖u‖ := hρ0.trans_le h1
    have h0 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith
    obtain ⟨t, ht⟩ := cis_surj (norm_pos_iff.1 hu)
    have hR : 0 < R u := mul_pos h0 (Real.rpow_pos_of_pos hu _)
    have h3 : (R u) ^ κ = (1 - ‖u‖ ^ 2) ^ κ * ‖u‖ := by
      simp only [R]
      rw [Real.mul_rpow h0.le (Real.rpow_pos_of_pos hu _).le, ← Real.rpow_mul hu.le, inv_mul_cancel₀ hκ.ne, Real.rpow_one]
    rw [hD θ u t (norm_pos_iff.1 hu) ht, ← hP.endd θ t (R u) hR (hρ _ h1 h2), h3]
    congr 2
    rw [km]
    conv_lhs => rw [ht]
    simp only [norm_mul, Complex.norm_real, norm_norm, cis_norm, mul_one, Complex.real_smul]
    push_cast; ring
  let p : ℝ × ℂ → V 1 := fun q => if ‖q.2‖ < ρ then P (q.1, km κ q.2) else D q.1 q.2
  have p1 : ∀ θ u, ‖u‖ < 1 → p (θ, u) = P (θ, km κ u) := by
    intro θ u hu
    by_cases h1 : ‖u‖ < ρ
    · exact if_pos h1
    · rw [hPD θ u (not_lt.1 h1) hu]; exact if_neg h1
  have p2 : ∀ θ u, ρ ≤ ‖u‖ → p (θ, u) = D θ u := fun θ u hu => if_neg (not_lt.2 hu)
  have p3 : ∀ θ u, ‖u‖ = 1 → ∀ t, u = cis t → p (θ, u) = C (0, t, 0) := by
    intro θ u hu t ht
    rw [p2 _ _ (by linarith), hD θ u t (norm_pos_iff.1 (by linarith)) (by rw [hu]; simpa using ht)]
    simp only [R, hu, one_pow, sub_self, zero_mul]
    exact h.zer _ _
  have hn : ∀ θ₀ u₀, ContinuousAt (fun q : ℝ × ℂ => ‖q.2‖) (θ₀, u₀) := fun θ₀ u₀ => by fun_prop
  have o1 : ∀ θ₀ u₀, ‖u₀‖ < 1 → ∀ᶠ q : ℝ × ℂ in 𝓝 (θ₀, u₀), p q = P (q.1, km κ q.2) := fun θ₀ u₀ hu => by
    filter_upwards [(hn θ₀ u₀).eventually (gt_mem_nhds hu)] with q hq using p1 _ _ hq
  -- the collar formula in smooth polar coordinates
  have Dloc : ∀ θ₀ u₀, ρ < ‖u₀‖ → ∃ T : ℂ → ℝ, ContDiffAt ℝ ∞ (fun u : ℂ => (T u, R u)) u₀ ∧
      (‖u₀‖ = 1 → Function.Injective (fderiv ℝ (fun u => (T u, R u)) u₀)) ∧
      ∀ᶠ q : ℝ × ℂ in 𝓝 (θ₀, u₀), p q = C (q.1, T q.2, R q.2) := by
    intro θ₀ u₀ hu
    have hu0 : u₀ ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨t₀, ht⟩ := cis_surj hu0
    obtain ⟨T, T1, -, T3, T4, T5⟩ := ob_polar hκ hu0 ht
    have T6 : ContDiffAt ℝ ∞ R u₀ := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.mul T4
    refine ⟨T, T1.prodMk T6, fun hu1 => ?_, ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have d1 := (T1.differentiableAt (by simp)).hasFDerivAt
      have d2 := (T4.differentiableAt (by simp)).hasFDerivAt
      have d3 : HasFDerivAt (fun u : ℂ => 1 - ‖u‖ ^ 2) (-(2 • innerSL ℝ u₀)) u₀ := by
        simpa using ((hasStrictFDerivAt_norm_sq u₀).hasFDerivAt).const_sub (1 : ℝ)
      have d4 := d3.mul d2
      have d5 : HasFDerivAt (fun u => (T u, R u)) _ u₀ := d1.prodMk d4
      have d6 : HasFDerivAt (fun u : ℂ => ‖u‖ ^ κ⁻¹) ((κ⁻¹ * ‖u₀‖ ^ (κ⁻¹ - 1)) • fderiv ℝ (fun u : ℂ => ‖u‖) u₀) u₀ :=
        ((contDiffAt_norm ℝ hu0).differentiableAt (n := ∞) (by simp)).hasFDerivAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hu0))
      have d7 : HasFDerivAt (fun u : ℂ => ‖u‖ ^ 2) ((2 * ‖u₀‖) • fderiv ℝ (fun u : ℂ => ‖u‖) u₀) u₀ := by
        simpa using ((contDiffAt_norm ℝ hu0).differentiableAt (n := ∞) (by simp)).hasFDerivAt.pow 2
      have d8 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (d7.unique (hasStrictFDerivAt_norm_sq u₀).hasFDerivAt)
      rw [d5.fderiv] at hv
      have hv1 := congrArg Prod.fst hv
      have hv2 := congrArg Prod.snd hv
      simp only [ContinuousLinearMap.prod_apply, Prod.fst_zero, Prod.snd_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, hu1, one_pow, sub_self, zero_smul, zero_add, Real.one_rpow, one_smul, smul_eq_mul, zero_mul, mul_one, one_mul,
        neg_eq_zero] at hv1 hv2 d8
      have d9 : fderiv ℝ (fun u : ℂ => ‖u‖) u₀ v = 0 := by rw [hv2] at d8; linarith
      refine (injective_iff_map_eq_zero _).1 T5 v ?_
      rw [(d1.prodMk d2).fderiv, ContinuousLinearMap.prod_apply, hv1, d6.fderiv, ContinuousLinearMap.smul_apply, d9, smul_zero]; rfl
    · have hs : ContinuousAt (Prod.snd : ℝ × ℂ → ℂ) (θ₀, u₀) := continuousAt_snd
      filter_upwards [hs.eventually T3, hs.eventually (isOpen_ne.mem_nhds hu0), (hn θ₀ u₀).eventually (lt_mem_nhds hu)] with q a1 a2 a3
      exact (p2 q.1 q.2 (le_of_lt a3)).trans (hD _ _ _ a2 a1)
  have hsm : ContDiff ℝ ∞ p := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨θ, u⟩
    rcases lt_or_ge ‖u‖ 1 with hu | hu
    · have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => P (q.1, km κ q.2)) (θ, u) :=
        hP.sm.contDiffAt.comp (θ, u) (contDiffAt_fst.prodMk (ContDiffAt.comp (θ, u) (g := km κ) (f := Prod.snd) (km_smooth hu) contDiffAt_snd))
      exact a1.congr_of_eventuallyEq (o1 θ u hu)
    · obtain ⟨T, T1, -, T3⟩ := Dloc θ u (by linarith)
      have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => C (q.1, T q.2, R q.2)) (θ, u) :=
        h.sm.contDiffAt.comp (θ, u) (contDiffAt_fst.prodMk (ContDiffAt.comp (θ, u) (g := fun u : ℂ => (T u, R u)) (f := Prod.snd) T1 contDiffAt_snd))
      exact a1.congr_of_eventuallyEq T3
  have hcirc : ∀ u : ℂ, ‖u‖ = 1 → ∃ t, u = cis t := fun u hu => by
    obtain ⟨t, ht⟩ := cis_surj (norm_pos_iff.1 (by rw [hu]; exact one_pos : 0 < ‖u‖))
    exact ⟨t, by rw [hu] at ht; simpa using ht⟩
  refine ⟨p, hsm, fun θ u => ?_, fun q => ?_, fun θ t => p3 _ _ (cis_norm t) t rfl, fun θ u hu v hv huv => ?_, fun θ u hu => ?_,
    fun θ u hu => by rw [p1 _ _ hu]; exact hP.nQ _, fun θ u hu => by rw [p1 _ _ hu]; exact hP.phase _ _, fun θ y h1 h2 h3 => ?_⟩
  · by_cases h1 : ‖u‖ < 1
    · rw [p1 _ _ h1, p1 _ _ h1, hP.per]
    · rw [p2 _ _ (by linarith), p2 _ _ (by linarith)]; exact h.perθ _ _ _
  · obtain ⟨θ, u⟩ := q
    by_cases h1 : ‖u‖ < 1
    · rw [p1 _ _ h1]; exact hP.lev _
    · rw [p2 _ _ (by linarith)]; exact h.lev _
  · rw [mem_closedBall_zero_iff] at hu hv
    change p (θ, u) = p (θ, v) at huv
    have hbQ : ∀ w : ℂ, ‖w‖ = 1 → p (θ, w) ∈ Q := fun w hw => by
      obtain ⟨t, ht⟩ := hcirc w hw
      rw [p3 θ w hw t ht]; exact (h.Qeq _).2 ⟨t, rfl⟩
    rcases hu.lt_or_eq with h1 | h1 <;> rcases hv.lt_or_eq with h2 | h2
    · rw [p1 _ _ h1, p1 _ _ h2] at huv
      exact km_inj hκ h1 h2 (hP.inj θ huv)
    · exact absurd (by rw [← p1 _ _ h1, huv]; exact hbQ v h2) (hP.nQ (θ, km κ u))
    · exact absurd (by rw [← p1 _ _ h2, ← huv]; exact hbQ u h1) (hP.nQ (θ, km κ v))
    · obtain ⟨t, ht⟩ := hcirc u h1
      obtain ⟨t', ht'⟩ := hcirc v h2
      rw [p3 θ u h1 t ht, p3 θ v h2 t' ht'] at huv
      obtain ⟨n, rfl⟩ := h.inj0 _ _ huv
      rw [ht, ht', cis_add, cis_int, mul_one]
  · have hc : ContinuousAt (fun w : ℂ => ((θ, w) : ℝ × ℂ)) u := by fun_prop
    rcases hu.lt_or_eq with h1 | h1
    · have a1 : (fun z => p (θ, z)) =ᶠ[𝓝 u] fun z => P (θ, km κ z) := hc.eventually (o1 θ u h1)
      have a2 : HasFDerivAt (fun z => P (θ, z)) (fderiv ℝ (fun z => P (θ, z)) (km κ u)) (km κ u) :=
        ((hP.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
      have a3 : HasFDerivAt (fun z => P (θ, km κ z)) _ u := HasFDerivAt.comp u (f := km κ) a2 ((km_smooth h1).differentiableAt (by simp)).hasFDerivAt
      rw [a1.fderiv_eq, a3.fderiv]
      exact (hP.dinj _ _).comp (km_dinj hκ h1)
    · obtain ⟨T, T1, T2, T3⟩ := Dloc θ u (by linarith)
      have a1 : (fun z => p (θ, z)) =ᶠ[𝓝 u] fun z => C (θ, T z, R z) := hc.eventually T3
      have a2 : HasFDerivAt (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (T u, R u)) (T u, R u) :=
        ((h.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
      have a3 : HasFDerivAt (fun z => C (θ, T z, R z)) _ u := HasFDerivAt.comp u (f := fun z : ℂ => (T z, R z)) a2 (T1.differentiableAt (by simp)).hasFDerivAt
      rw [a1.fderiv_eq, a3.fderiv]
      refine (h.dinj0 θ _ _ ?_).comp (T2 h1)
      have : R u = 0 := by simp only [R, h1, one_pow, sub_self, zero_mul]
      rw [this, abs_zero]; exact h.εpos.le
  · obtain ⟨z, hz⟩ := hP.surj θ y h1 h2 h3
    obtain ⟨u, hu, rfl⟩ := km_surj hκ z
    exact ⟨u, hu, by rw [p1 _ _ hu, hz]⟩

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- A diffeomorphism of the circle extends to a norm-preserving diffeomorphism of the plane. -/
private theorem ob_twist {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ s, h (s + 1) = h s + 1) (hd : ∀ s, 0 < deriv h s) :
    ∃ δ : ℂ → ℂ, ContDiff ℝ ∞ δ ∧ (∀ z, ‖δ z‖ = ‖z‖) ∧ Function.Bijective δ ∧ (∀ z, Function.Injective (fderiv ℝ δ z)) ∧
      ∀ t, δ (cis t) = cis (h t) := by
  exact exists_norm_preserving_extension_of_circle_diffeo hh h1 hd

end FiniteEnergyPlane
end

section
namespace FiniteEnergyPlane
section TNBB
 open Set Filter Topology Metric
 open scoped ContDiff NNReal Real
 open HryniewiczCriterion (R4)
end TNBB
section TNBB3
 open Set Filter Topology Metric
 open scoped ContDiff NNReal Real
 open HryniewiczCriterion (R4 hamiltonianVectorField)
/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def obnTo : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def obnOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem obn_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (obnOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x obnOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]


end TNBB3
section TNBE1
 open MeasureTheory Metric Filter Topology
 open scoped ContDiff ENNReal NNReal Real
 open HryniewiczCriterion (R4 Plane hamiltonianVectorField)
private lemma obns_degree (φ : ℝ → ℝ) (hφ : Continuous φ) (hm : StrictMono φ) (k : ℤ)
    (hper : ∀ s, φ (s + 1) = φ s + 2 * π * k)
    (hne : ∀ s, 0 < s → s < 1 → Complex.exp ((φ s : ℂ) * Complex.I) ≠
      Complex.exp ((φ 0 : ℂ) * Complex.I)) : k = 1 := by
  have h1 : φ 1 = φ 0 + 2 * π * k := by simpa using hper 0
  have h01 : φ 0 < φ 1 := hm one_pos
  have hk : 0 < k := by
    by_contra h
    push Not at h
    have : (k : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  by_contra hk1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo zero_le_one hφ.continuousOn
    (show φ 0 + 2 * π ∈ Set.Ioo (φ 0) (φ 1) by
      constructor <;> nlinarith [Real.pi_pos])
  refine hne s hs.1 hs.2 ?_
  rw [hs']
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `Plane → ℂ` as a continuous linear map. -/
private noncomputable def obnsI : Plane →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

private lemma obnsI_apply (p : Plane) : obnsI p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [obnsI]

private lemma obnsI_inj : Function.Injective obnsI := by
  intro p q h
  rw [obnsI_apply, obnsI_apply] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma obnsI_normSq (p : Plane) : ‖obnsI p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, obnsI_apply, Complex.normSq_mk]; ring

end TNBE1
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open HryniewiczCriterion (R4 Plane hamiltonianVectorField)
variable {H : V 1 → ℝ} {F : V 1 → ℂ} {Q : Set (V 1)}
/-- `F` has smooth local phases, increasing along the Reeb field -/
private def HasPha (H : V 1 → ℝ) (Q : Set (V 1)) (F : V 1 → ℂ) : Prop :=
  ∀ y, H y = 1 → y ∉ Q → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧ (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = cis (g y')) ∧
    0 < fderiv ℝ g y (reeb H y)

private theorem DP.comp {c : ℝ → V 1} {p : ℝ × ℂ → V 1} (hp : DP H Q F c p) {δ : ℂ → ℂ} (h1 : ContDiff ℝ ∞ δ) (h2 : ∀ z, ‖δ z‖ = ‖z‖)
    (h3 : Function.Bijective δ) (h4 : ∀ z, Function.Injective (fderiv ℝ δ z)) {h : ℝ → ℝ} (h5 : ∀ t, δ (cis t) = cis (h t)) :
    DP H Q F (fun t => c (h t)) (fun q => p (q.1, δ q.2)) where
  sm := hp.sm.comp (contDiff_fst.prodMk (h1.comp contDiff_snd))
  per θ z := hp.per _ _
  lev q := hp.lev _
  bd θ t := by change p (θ, δ (cis t)) = _; rw [h5]; exact hp.bd _ _
  inj θ z hz w hw hzw := h3.1 (hp.inj θ (by rw [mem_closedBall_zero_iff, h2]; exact mem_closedBall_zero_iff.1 hz)
    (by rw [mem_closedBall_zero_iff, h2]; exact mem_closedBall_zero_iff.1 hw) hzw)
  dinj θ z hz := by
    have a1 : HasFDerivAt (fun z => p (θ, z)) (fderiv ℝ (fun z => p (θ, z)) (δ z)) (δ z) :=
      ((hp.sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
    have a2 : HasFDerivAt (fun z => p (θ, δ z)) _ z := HasFDerivAt.comp z (f := δ) a1 (h1.differentiable (by simp) z).hasFDerivAt
    change Function.Injective (fderiv ℝ (fun z => p (θ, δ z)) z)
    rw [a2.fderiv]
    exact (hp.dinj θ _ (by rw [h2]; exact hz)).comp (h4 z)
  nQ θ z hz := hp.nQ _ _ (by rw [h2]; exact hz)
  phase θ z hz := hp.phase _ _ (by rw [h2]; exact hz)
  surj θ y a b d := by
    obtain ⟨z, hz, h6⟩ := hp.surj θ y a b d
    obtain ⟨w, rfl⟩ := h3.2 z
    exact ⟨w, by rwa [h2] at hz, h6⟩

private theorem DP.full {c : ℝ → V 1} {p : ℝ × ℂ → V 1} (hp : DP H Q F c p) (hF : HasPha H Q F) {θ : ℝ} {z : ℂ} (hz : ‖z‖ < 1) :
    Function.Injective (fderiv ℝ p (θ, z)) ∧ reeb H (p (θ, z)) ∉ range (fderiv ℝ (fun z => p (θ, z)) z) := by
  obtain ⟨g, g1, g2, g3⟩ := hF _ (hp.lev (θ, z)) (hp.nQ θ z hz)
  have hg : Pha H F g (p (θ, z)) := ⟨g1.self_of_nhds.differentiableAt (by simp), g2⟩
  have hd := (hp.sm.differentiable (by simp) (θ, z)).hasFDerivAt
  have key : ∀ (a : ℝ) (v : ℂ), fderiv ℝ g (p (θ, z)) (fderiv ℝ p (θ, z) (a, v)) = a := by
    intro a v
    have h1 : HasDerivAt (fun s : ℝ => ((θ + s * a, z + s • v) : ℝ × ℂ)) (a, v) 0 := by
      have b1 := ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add θ
      have b2 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
      rw [one_mul] at b1; rw [one_smul] at b2
      exact b1.prodMk b2
    have h0 : ((θ + 0 * a, z + (0 : ℝ) • v) : ℝ × ℂ) = (θ, z) := by simp
    have h2 : HasDerivAt (fun s : ℝ => p (θ + s * a, z + s • v)) (fderiv ℝ p (θ, z) (a, v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((θ + s * a, z + s • v) : ℝ × ℂ)) (by rw [h0]; exact hd) h1
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖z + s • v‖ < 1 := by
      have hc : ContinuousAt (fun s : ℝ => ‖z + s • v‖) 0 := by fun_prop
      exact hc.eventually (gt_mem_nhds (by simpa using hz))
    refine hg.curve h2 (by simp) (Eventually.of_forall fun s => hp.lev _) (ϑ := fun s => θ + s * a) ?_ ?_
    · have b1 := ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add θ
      rwa [one_mul] at b1
    · filter_upwards [h3] with s hs using hp.phase _ _ hs
  have hs : ∀ v, fderiv ℝ (fun z => p (θ, z)) z v = fderiv ℝ p (θ, z) (0, v) := by
    intro v
    have h1 : HasFDerivAt (fun z : ℂ => ((θ, z) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z := by
      have := (hasFDerivAt_const θ z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
      exact this
    have h2 : HasFDerivAt (fun z => p (θ, z)) _ z := HasFDerivAt.comp z (f := fun z : ℂ => ((θ, z) : ℝ × ℂ)) hd h1
    rw [h2.fderiv]; rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, v⟩ hv
    have h1 := key a v
    rw [hv, map_zero] at h1
    subst h1
    rw [← hs] at hv
    rw [(injective_iff_map_eq_zero _).1 (hp.dinj θ z hz.le) v hv]; rfl
  · rintro ⟨v, hv⟩
    rw [hs] at hv
    have h1 := key 0 v
    rw [hv] at h1
    exact g3.ne' h1

/-- the boundary in Hamiltonian time -/
private theorem ob_param (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (hR : R.IsPrime) (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) {p : ℝ × ℂ → V 1}
    (hp : DP H Q F (fun t => P.x (P.T * t)) p) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s + 1) ∧ (∀ s, 0 < deriv h s) ∧ ∀ s, P.x (P.T * h s) = ofR4 (R.x (R.T * s)) := by
  have hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel (fun x => H (ofR4 x)) := (periodicOrbit_bridge (fun x => H (ofR4 x))).1.1 hH
  let e : ℂ → V 1 := fun z => p (0, z)
  have heC : ContDiff ℝ ∞ e := hp.sm.comp (contDiff_const.prodMk contDiff_id)
  set E : Plane → R4 := fun p => toR4 (e (obnsI p)) with hE
  have hEC : ContDiff ℝ ∞ E := obnTo.contDiff.comp (heC.comp obnsI.contDiff)
  have hEd : ∀ p v, fderiv ℝ E p v = toR4 (fderiv ℝ e (obnsI p) (obnsI v)) := by
    intro p v
    have h : HasFDerivAt E (obnTo.comp ((fderiv ℝ e (obnsI p)).comp obnsI)) p :=
      obnTo.hasFDerivAt.comp p ((heC.differentiable (by simp) (obnsI p)).hasFDerivAt.comp p obnsI.hasFDerivAt)
    rw [h.fderiv]; rfl
  have hto : Function.Injective toR4 := fun a b h => congrArg ofR4 h
  have hmem : ∀ p ∈ HryniewiczCriterion.closedUnitDisk, ‖obnsI p‖ ≤ 1 := by
    intro p hp
    have h1 : ‖obnsI p‖ ^ 2 ≤ 1 := by rw [obnsI_normSq]; exact hp
    nlinarith [norm_nonneg (obnsI p)]
  have hcirc : ∀ p, p ∈ HryniewiczCriterion.unitCircle ↔ ‖obnsI p‖ = 1 := by
    intro p
    have h1 : p ∈ HryniewiczCriterion.unitCircle ↔ ‖obnsI p‖ ^ 2 = 1 := by rw [obnsI_normSq]; rfl
    rw [h1]
    constructor
    · intro h; nlinarith [norm_nonneg (obnsI p)]
    · intro h; rw [h]; norm_num
  have hEemb : HryniewiczCriterion.IsSmoothDiskEmbedding E := by
    refine ⟨hEC, fun p' hp' q hq h => ?_, fun p' hp' v w h => ?_⟩
    · exact obnsI_inj (hp.inj 0 (mem_closedBall_zero_iff.2 (hmem p' hp')) (mem_closedBall_zero_iff.2 (hmem q hq)) (hto h))
    · rw [hEd, hEd] at h
      exact obnsI_inj (hp.dinj 0 _ (hmem p' hp') (hto h))
  have hebd : ∀ t, e (cis t) = P.x (P.T * t) := fun t => hp.bd 0 t
  have hEbd : E '' HryniewiczCriterion.unitCircle = R.image := by
    ext y
    constructor
    · rintro ⟨p', hp', rfl⟩
      have h1 := (hcirc p').1 hp'
      obtain ⟨t, ht⟩ := cis_surj (norm_pos_iff.1 (by rw [h1]; exact one_pos : 0 < ‖obnsI p'‖))
      rw [h1, Complex.ofReal_one, one_mul] at ht
      have h2 : e (obnsI p') ∈ range P.x := by rw [ht, hebd]; exact mem_range_self _
      rw [hrange] at h2
      obtain ⟨τ, hτ⟩ := h2
      exact ⟨τ, congrArg toR4 hτ⟩
    · rintro ⟨τ, rfl⟩
      have h1 : ofR4 (R.x τ) ∈ range P.x := by rw [hrange]; exact ⟨τ, rfl⟩
      obtain ⟨s, hs⟩ := h1
      have hz2 : obnsI ![(cis (s / P.T)).re, (cis (s / P.T)).im] = cis (s / P.T) := by rw [obnsI_apply]; rfl
      refine ⟨![(cis (s / P.T)).re, (cis (s / P.T)).im], (hcirc _).2 (by rw [hz2, cis_norm]), ?_⟩
      change toR4 (e (obnsI ![(cis (s / P.T)).re, (cis (s / P.T)).im])) = R.x τ
      rw [hz2, hebd, mul_div_cancel₀ _ P.T_pos.ne', hs]; rfl
  obtain ⟨u, huC, huper, hucirc, heu⟩ :=
    HryniewiczCriterion.exists_circle_param_of_image_eq (fun x => H (ofR4 x)) hH₀ R E hEemb hEbd
  set c : ℝ → ℂ := fun s => obnsI (u s) with hc
  have hcC : ContDiff ℝ ∞ c := obnsI.contDiff.comp huC
  have hcper : ∀ s, c (s + 1) = c s := fun s => by simp only [hc, huper]
  have hcn : ∀ s, ‖c s‖ = 1 := fun s => (hcirc _).1 (hucirc s)
  have hec : ∀ s, e (c s) = ofR4 (R.x (R.T * s)) := fun s => congrArg ofR4 (heu s)
  obtain ⟨φ, kφ, hφC, hφper, hφpol, -⟩ := exists_contDiff_polar_of_periodic c hcC hcper
    (fun s h => by have := hcn s; rw [h] at this; simp at this)
  have hcφ : ∀ s, c s = Complex.exp ((φ s : ℂ) * Complex.I) := by
    intro s
    have := hφpol s
    rw [hcn] at this; simpa using this
  let h : ℝ → ℝ := fun s => φ s / (2 * Real.pi)
  have hh : ContDiff ℝ ∞ h := hφC.div_const _
  have hcis : ∀ s, c s = cis (h s) := fun s => by
    rw [hcφ, cis]; congr 3; simp only [h]; field_simp
  have hx : ∀ s, P.x (P.T * h s) = ofR4 (R.x (R.T * s)) := fun s => by rw [← hebd, ← hcis, hec]
  have hhd : ∀ s, HasDerivAt h (deriv h s) s := fun s => (hh.differentiable (by simp) s).hasDerivAt
  have hh' : ∀ s, 0 < deriv h s := by
    intro s
    have h1 : HasDerivAt (fun s => P.x (P.T * h s)) ((P.T * deriv h s) • reeb H (P.x (P.T * h s))) s :=
      (P.hasDerivAt (P.T * h s)).scomp s ((hhd s).const_mul P.T)
    have h2 : HasDerivAt (fun s => ofR4 (R.x (R.T * s))) (R.T • hamVF H (ofR4 (R.x (R.T * s)))) s := by
      have h3 : HasDerivAt (fun s : ℝ => R.T * s) R.T s := by simpa using (hasDerivAt_id s).const_mul R.T
      have h5 := obnOf.hasFDerivAt.comp_hasDerivAt s ((R.trajectory.1 (R.T * s)).scomp s h3)
      rw [map_smul, obn_hvf H hH.1] at h5
      exact h5
    rw [← funext hx] at h2
    have h3 := h1.unique h2
    rw [← hx] at h3
    have hs := ka_reeb_spec H hH (P.x (P.T * h s)) (P.mem _)
    have h4 := congrArg (liouvilleCLM (P.x (P.T * h s))) h3
    rw [map_smul, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, hs.2.1, smul_eq_mul, mul_one, smul_eq_mul] at h4
    have h5 : 0 < P.T * deriv h s := by rw [h4]; exact mul_pos R.T_pos hs.1
    exact (mul_pos_iff_of_pos_left P.T_pos).1 h5
  have hφm : StrictMono φ := by
    have hm := strictMono_of_deriv_pos hh'
    intro a b hab
    have := hm hab
    simp only [h] at this
    exact (div_lt_div_iff_of_pos_right (by positivity)).1 this
  have hkφ : kφ = 1 := by
    refine obns_degree φ hφC.continuous hφm kφ hφper ?_
    intro s hs0 hs1 h
    rw [← hcφ, ← hcφ] at h
    have h1 : ofR4 (R.x (R.T * s)) = ofR4 (R.x (R.T * 0)) := by rw [← hec, ← hec, h]
    have h2 : R.x (R.T * s) = R.x 0 := by
      have := congrArg toR4 h1; rw [mul_zero] at this; exact this
    exact hR (R.T * s) (mul_pos R.T_pos hs0) (by nlinarith [R.T_pos]) h2
  refine ⟨h, hh, fun s => ?_, hh', hx⟩
  simp only [h, hφper, hkφ, Int.cast_one, mul_one]
  field_simp

private theorem ob_final (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (hR : R.IsPrime) (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) (hF : HasPha H (range P.x) F) {p₀ : ℝ × ℂ → V 1}
    (hp₀ : DP H (range P.x) F (fun t => P.x (P.T * t)) p₀) :
    ∃ page : ℝ → Plane → R4,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆ HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk, F (ofR4 (page θ u)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨h, h1, h2, h3, h4⟩ := ob_param hH P R hR hrange hp₀
  obtain ⟨δ, d1, d2, d3, d4, d5⟩ := ob_twist h1 h2 h3
  have hp := hp₀.comp d1 d2 d3 d4 d5
  set p : ℝ × ℂ → V 1 := fun q => p₀ (q.1, δ q.2)
  have hto : Function.Injective toR4 := fun a b h => congrArg ofR4 h
  have hopen : ∀ u, u ∈ HryniewiczCriterion.openUnitDisk ↔ ‖obnsI u‖ < 1 := by
    intro u
    have h1 : u ∈ HryniewiczCriterion.openUnitDisk ↔ ‖obnsI u‖ ^ 2 < 1 := by rw [obnsI_normSq]; rfl
    rw [h1]; constructor <;> intro h <;> nlinarith [norm_nonneg (obnsI u)]
  have hcl : ∀ u ∈ HryniewiczCriterion.closedUnitDisk, ‖obnsI u‖ ≤ 1 := by
    intro u hu
    have h1 : ‖obnsI u‖ ^ 2 ≤ 1 := by rw [obnsI_normSq]; exact hu
    nlinarith [norm_nonneg (obnsI u)]
  have hsurj : ∀ z : ℂ, obnsI ![z.re, z.im] = z := fun z => by rw [obnsI_apply]; rfl
  have hpθ : ∀ θ, ContDiff ℝ ∞ fun z => p (θ, z) := fun θ => hp.sm.comp (contDiff_const.prodMk contDiff_id)
  have hd1 : ∀ θ u v, fderiv ℝ (fun u => toR4 (p (θ, obnsI u))) u v = toR4 (fderiv ℝ (fun z => p (θ, z)) (obnsI u) (obnsI v)) := by
    intro θ u v
    have a := HasFDerivAt.comp u (f := fun u => obnsI u) ((hpθ θ).differentiable (by simp) (obnsI u)).hasFDerivAt obnsI.hasFDerivAt
    have b : HasFDerivAt (fun u => toR4 (p (θ, obnsI u))) (obnTo.comp ((fderiv ℝ (fun z => p (θ, z)) (obnsI u)).comp obnsI)) u :=
      HasFDerivAt.comp u (g := obnTo) (f := fun u => p (θ, obnsI u)) obnTo.hasFDerivAt a
    rw [b.fderiv]; rfl
  refine ⟨fun θ u => toR4 (p (θ, obnsI u)), ?_, fun θ u => ?_, fun θ => ⟨?_, ?_, ?_⟩, ?_, fun θ t => ?_, fun θ u hu => ?_, fun y hy hyR => ?_,
    fun θ u hu => ?_, fun θ u hu => hp.phase θ _ ((hopen u).1 hu)⟩
  · exact obnTo.contDiff.comp (hp.sm.comp (contDiff_fst.prodMk (obnsI.contDiff.comp contDiff_snd)))
  · exact congrArg toR4 (hp.per _ _)
  · exact obnTo.contDiff.comp ((hpθ θ).comp obnsI.contDiff)
  · intro u hu v hv huv
    exact obnsI_inj (hp.inj θ (mem_closedBall_zero_iff.2 (hcl u hu)) (mem_closedBall_zero_iff.2 (hcl v hv)) (hto huv))
  · intro u hu v w hvw
    rw [hd1, hd1] at hvw
    exact obnsI_inj (hp.dinj θ _ (hcl u hu) (hto hvw))
  · rintro θ y ⟨u, -, rfl⟩
    exact hp.lev (θ, obnsI u)
  · have a : obnsI (HryniewiczCriterion.circlePoint t) = cis t := by
      rw [obnsI_apply, cis]
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]; rfl
      · rw [Complex.exp_ofReal_mul_I_im]; rfl
    change toR4 (p (θ, obnsI (HryniewiczCriterion.circlePoint t))) = _
    rw [a, hp.bd, h4]; rfl
  · rintro ⟨v, hv⟩
    rw [hd1, obn_hvf H hH.1] at hv
    have hv' := hto hv
    refine (hp.full hF ((hopen u).1 hu) (θ := θ)).2 ⟨(liouville (p (θ, obnsI u)) (hamVF H (p (θ, obnsI u))))⁻¹ • obnsI v, ?_⟩
    rw [map_smul, hv']; rfl
  · have hyS : H (ofR4 y) = 1 := hy
    have hyQ : ofR4 y ∉ range P.x := by
      rw [hrange]; rintro ⟨τ, hτ⟩; exact hyR ⟨τ, congrArg toR4 hτ⟩
    obtain ⟨g, -, g2, -⟩ := hF _ hyS hyQ
    have hFy := g2.self_of_nhds hyS
    have hFr : F (ofR4 y) = cis (Int.fract (g (ofR4 y))) := by
      rw [hFy]
      conv_lhs => rw [← Int.fract_add_floor (g (ofR4 y))]
      rw [cis_add, cis_int, mul_one]
    obtain ⟨z, hz, hz'⟩ := hp.surj _ _ hyS hyQ hFr
    refine ⟨(Int.fract (g (ofR4 y)), ![z.re, z.im]), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hopen _).2 (by rw [hsurj]; exact hz), ?_⟩, ?_⟩
    · change toR4 (p (_, obnsI ![z.re, z.im])) = y
      rw [hsurj, hz']; rfl
    · rintro ⟨θ, u⟩ ⟨a1, a2, a3⟩
      have a3' : p (θ, obnsI u) = ofR4 y := congrArg ofR4 a3
      have a4 := hp.phase θ _ ((hopen u).1 a2)
      rw [a3', hFr] at a4
      obtain ⟨n, hn⟩ := cis_eq a4
      have a5 : Int.fract (g (ofR4 y)) = θ := by
        have b1 := Int.fract_eq_self.2 (show 0 ≤ θ ∧ θ < 1 from a1)
        rw [← b1, ← Int.fract_fract (g (ofR4 y))]
        first
          | exact (congrArg Int.fract hn).trans (Int.fract_add_intCast _ _)
          | exact ((congrArg Int.fract hn).trans (Int.fract_add_intCast _ _)).symm
      rw [← a5] at a3' ⊢
      have a6 := hp.inj _ (mem_closedBall_zero_iff.2 ((hopen u).1 a2).le) (mem_closedBall_zero_iff.2 hz.le) (a3'.trans hz'.symm)
      have a7 : u = ![z.re, z.im] := obnsI_inj (by rw [hsurj]; exact a6)
      rw [a7]
  · have a1 : HasFDerivAt (fun q : ℝ × Plane => ((q.1, obnsI q.2) : ℝ × ℂ)) ((ContinuousLinearMap.id ℝ ℝ).prodMap obnsI) (θ, u) :=
      ((ContinuousLinearMap.id ℝ ℝ).prodMap obnsI).hasFDerivAt
    have a2 := HasFDerivAt.comp (θ, u) (f := fun q : ℝ × Plane => ((q.1, obnsI q.2) : ℝ × ℂ)) (hp.sm.differentiable (by simp) (θ, obnsI u)).hasFDerivAt a1
    have a3 : HasFDerivAt (fun q : ℝ × Plane => toR4 (p (q.1, obnsI q.2))) (obnTo.comp ((fderiv ℝ p (θ, obnsI u)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap obnsI))) (θ, u) :=
      HasFDerivAt.comp (θ, u) (g := obnTo) (f := fun q : ℝ × Plane => p (q.1, obnsI q.2)) obnTo.hasFDerivAt a2
    rw [a3.fderiv]
    rintro ⟨a, v⟩ ⟨b, w⟩ hvw
    have a4 := (hp.full hF ((hopen u).1 hu) (θ := θ)).1 (hto hvw)
    have a5 : ((a, obnsI v) : ℝ × ℂ) = (b, obnsI w) := a4
    obtain ⟨b1, b2⟩ := Prod.mk.inj a5
    exact Prod.ext b1 (obnsI_inj b2)

/-- the open book from collar data -/
private theorem ob_assemble (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x)))
    (hR : R.IsPrime) (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) (hF : HasPha H (range P.x) F)
    {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1} (S : Sec H (range P.x) Φ e) (hFe : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    {C : ℝ × ℝ × ℝ → V 1} {κ ε : ℝ} (h : CC H (range P.x) e F C κ ε) (h0 : ∀ t, C (0, t, 0) = P.x (P.T * t)) :
    ∃ p, DP H (range P.x) F (fun t => P.x (P.T * t)) p := by
  obtain ⟨Ξ, X⟩ := exists_WF hH h hF
  obtain ⟨p, r₀, hr, hp⟩ := exists_PP S h X hFe
  obtain ⟨q, hq⟩ := exists_DP h hr hp
  rw [funext h0] at hq
  exact ⟨q, hq⟩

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

variable {H : V 1 → ℝ} {P : ReebOrbit H} {a b : ℝ → V 1}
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

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
 open KAo
section cut
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
end cut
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

/-- a global section by a plane -/
private def SB (H : V 1 → ℝ) (P : ReebOrbit H) (e : ℂ → V 1) : Prop :=
  ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
    (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
    (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
    ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e

private theorem SB.toSec {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {P : ReebOrbit H} {e : ℂ → V 1} (h : SB H P e) {Φ : ℝ → V 1 → V 1}
    (RR : RF H Φ) : Sec H (range P.x) Φ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : IsCompact (range P.x) := Function.Periodic.compact_of_continuous P.periodic P.T_pos.ne' (ReebOrbit.contDiff_x H hH P).continuous
  obtain ⟨emb, cl⟩ := ob_proper hc.isClosed h1.continuous h3 (fun z => (h2 z).2) h5
  have tr : ∀ y, H y = 1 → IsReebTrajectory H fun t => Φ t y := fun y hy => ⟨fun t => (RR.lev t y).trans hy, fun t => RR.der t y hy⟩
  refine ⟨hH, RR.sm, RR.zero, RR.grp, RR.dinj, RR.lev, RR.der, ob_Qinv RR, h1, fun z => (h2 z).1, fun z => (h2 z).2, h3, fun z v β hv => ?_,
    emb, fun y _ => cl y, fun y hy hq => (h6 _ (tr y hy) (by simp only [RR.zero]; exact hq)).1,
    fun y hy hq => (h6 _ (tr y hy) (by simp only [RR.zero]; exact hq)).2⟩
  have hβ : β = 0 := by
    by_contra hβ
    refine (h4 z).2 ⟨-(β⁻¹ • v), ?_⟩
    have : fderiv ℝ e z v = -(β • reeb H (e z)) := eq_neg_of_add_eq_zero_left hv
    rw [map_neg, map_smul, this, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  subst hβ
  rw [zero_smul, add_zero] at hv
  exact ⟨(h4 z).1 (hv.trans (map_zero _).symm), rfl⟩

private theorem exists_transverse_disk_openBook_with_phase_of_global_section_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e)
    (F : V 1 → ℂ)
    (hF : ∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y))
    (hFe : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ)
    (hκ : κ < 0)
    (hε : 0 < ε)
    (hC : ContDiff ℝ ∞ C)
    (hCl : ∀ p, H (C p) = 1)
    (hCθ : ∀ θ t r, C (θ + 1, t, r) = C (θ, t, r))
    (hCt : ∀ θ t r, C (θ, t + 1, r) = C (θ, t, r))
    (hC0 : ∀ θ t, C (θ, t, 0) = P.x (P.T * t))
    (hCP : ∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x)
    (hCF : ∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (hCe : ∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)))
    (hCi : ∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m)
    (hCd : ∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r)))
    (hCd0 : ∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r)))
    (hCn : ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r))
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → HryniewiczCriterion.Plane → HryniewiczCriterion.R4,
      ContDiff ℝ ∞ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × HryniewiczCriterion.Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) (θ, u))) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk, F (ofR4 (page θ u)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨Φ, RR⟩ := ob_flowRF hH
  have S := SB.toSec hH (P := P) ⟨he, hmem, hinj, himm, hprop, hret⟩ RR
  have hCC : CC H (range P.x) e F C κ ε := by
    refine ⟨hκ, hε, hC, hCl, hCθ, hCt, fun θ t => by rw [hC0, hC0], fun y => ?_, hCP, hCF, hCe, hCi, fun t t' h => ?_, hCd, hCd0, hCn⟩
    · constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ / P.T, by rw [hC0, mul_div_cancel₀ _ P.T_pos.ne']⟩
      · rintro ⟨t, rfl⟩; rw [hC0]; exact mem_range_self _
    · rw [hC0, hC0] at h
      obtain ⟨ρ, hρ, h1⟩ := exists_eq_add_int_mul_of_proj_add_eq_of_isPrime H hH P hP
      have h0 : ∀ τ, IsInXi H (P.x τ) 0 := fun τ => ⟨by rw [← ka_liouvilleCLM_apply, map_zero], map_zero _⟩
      obtain ⟨j, hj, -⟩ := h1 (P.T * t') (P.T * t) 0 0 (h0 _) (h0 _) (by rw [norm_zero]; exact hρ.le) (by rw [norm_zero]; exact hρ.le) (by rw [h])
      exact ⟨j, mul_left_cancel₀ P.T_pos.ne' (by rw [hj]; ring)⟩
  obtain ⟨q, hq⟩ := ob_assemble hH P R hR hrange hF S hFe hCC (hC0 0)
  exact ob_final hH P R hR hrange hF hq

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e)
    (F : V 1 → ℂ)
    (hF : ∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y))
    (hFe : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ)
    (hκ : κ < 0)
    (hε : 0 < ε)
    (hC : ContDiff ℝ ∞ C)
    (hCl : ∀ p, H (C p) = 1)
    (hCθ : ∀ θ t r, C (θ + 1, t, r) = C (θ, t, r))
    (hCt : ∀ θ t r, C (θ, t + 1, r) = C (θ, t, r))
    (hC0 : ∀ θ t, C (θ, t, 0) = P.x (P.T * t))
    (hCP : ∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x)
    (hCF : ∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (hCe : ∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)))
    (hCi : ∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m)
    (hCd : ∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r)))
    (hCd0 : ∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r)))
    (hCn : ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r))
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → HryniewiczCriterion.Plane → HryniewiczCriterion.R4,
      ContDiff ℝ ∞ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × HryniewiczCriterion.Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) (θ, u))) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk, F (ofR4 (page θ u)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) :=
  exists_transverse_disk_openBook_with_phase_of_global_section_aux H hH P hP e he hmem hinj himm hprop hret F hF hFe C κ ε hκ hε hC hCl hCθ hCt hC0 hCP hCF hCe hCi hCd hCd0 hCn R hR hrange

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `P = (x, T)` be a prime periodic Reeb orbit on a strictly star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴`, and
let `e : ℂ → S \ x(ℝ)` be a properly embedded plane transverse to the Reeb field which all Reeb
trajectories off `P` meet in forward and backward time. Suppose given a circle-valued phase function
`F` on `S \ x(ℝ)`, locally `exp (2πi g)` with `g` smooth and increasing along the Reeb field, with
`F = 1` exactly on `e(ℂ)`, and smooth collar coordinates `C (θ, t, r)` around `P` in which
`F = exp (2πiθ)` and the plane is `θ = 0`, parametrized as `C (0, t, r) = e (r^κ exp (2πit))` with
`κ < 0`. Then `P` is the binding of a smooth open book by closed disks `page θ` in `S`, all with
boundary `t ↦ x(Tt)`, transverse to the Hamiltonian vector field in the interior, whose interiors
foliate `S \ x(ℝ)` and lie in the level sets `F = exp (2πiθ)` of the phase function. -/
theorem exists_transverse_disk_openBook_with_phase_of_global_section (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e)
    (F : V 1 → ℂ)
    (hF : ∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y))
    (hFe : ∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e))
    (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ)
    (hκ : κ < 0)
    (hε : 0 < ε)
    (hC : ContDiff ℝ ∞ C)
    (hCl : ∀ p, H (C p) = 1)
    (hCθ : ∀ θ t r, C (θ + 1, t, r) = C (θ, t, r))
    (hCt : ∀ θ t r, C (θ, t + 1, r) = C (θ, t, r))
    (hC0 : ∀ θ t, C (θ, t, 0) = P.x (P.T * t))
    (hCP : ∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x)
    (hCF : ∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (hCe : ∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)))
    (hCi : ∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m)
    (hCd : ∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r)))
    (hCd0 : ∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r)))
    (hCn : ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r))
    (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (hR : R.IsPrime)
    (hrange : range P.x = range (fun τ => ofR4 (R.x τ))) :
    ∃ page : ℝ → HryniewiczCriterion.Plane → HryniewiczCriterion.R4,
      ContDiff ℝ ∞ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, HryniewiczCriterion.IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' HryniewiczCriterion.closedUnitDisk ⊆
        HryniewiczCriterion.energySurface (fun x => H (ofR4 x))) ∧
      (∀ θ t, page θ (HryniewiczCriterion.circlePoint t) = R.x (R.T * t)) ∧
      (∀ θ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        HryniewiczCriterion.hamiltonianVectorField (fun x => H (ofR4 x)) (page θ u) ∉
          Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ HryniewiczCriterion.energySurface (fun x => H (ofR4 x)), y ∉ R.image →
        ∃! z : ℝ × HryniewiczCriterion.Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ HryniewiczCriterion.openUnitDisk ∧
          page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × HryniewiczCriterion.Plane => page z.1 z.2) (θ, u))) ∧
      (∀ θ : ℝ, ∀ u ∈ HryniewiczCriterion.openUnitDisk, F (ofR4 (page θ u)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
  first
  | exact _root_.solution H hH P hP e he hmem hinj himm hprop hret F hF hFe C κ ε hκ hε hC hCl hCθ hCt hC0 hCP hCF hCe hCi hCd hCd0 hCn R hR hrange
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
