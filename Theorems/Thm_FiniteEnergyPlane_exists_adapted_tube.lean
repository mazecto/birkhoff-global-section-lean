import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff
import Definitions.Def_FiniteEnergyPlane_Setting
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_polar_of_periodic
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_exists_eq_add_int_mul_of_proj_add_eq_of_isPrime
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Definitions.Def_FiniteEnergyPlane_OpenBook

section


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

private theorem ka_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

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

private theorem ka_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [ka_dot_add_right]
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
end flow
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
end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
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
  have hx : ContDiff ℝ ∞ P.x := ReebOrbit.contDiff_x H hH P
  let G : ℝ × ℂ → V 1 := fun q => P.x (P.T * q.1) + Nt a b q.1 q.2
  have hG : ContDiff ℝ ∞ G := (hx.comp (contDiff_const.mul contDiff_fst)).add (Nt_smooth h)
  have xper : ∀ t, P.x (P.T * (t + 1)) = P.x (P.T * t) := fun t => by rw [mul_add, mul_one, P.periodic]
  have Nper : ∀ t w, Nt a b (t + 1) w = Nt a b t w := fun t w => by simp only [Nt, h.pa, h.pb]
  have Gper : ∀ t w, G (t + 1, w) = G (t, w) := fun t w => by simp only [G, xper, Nper]
  have G0 : ∀ t, G (t, 0) = P.x (P.T * t) := fun t => by simp only [G, Nt_zero, add_zero]
  have hSx : ∀ t, H (P.x t) = 1 := P.mem
  obtain ⟨c₀, hc₀, h1⟩ := ob_unif (U := {q | G q ≠ 0}) (isOpen_ne.preimage hG.continuous) (fun t => by
    change G (t, 0) ≠ 0; rw [G0]; exact star_ne hH (hSx _)) (fun t w => by change G (t + 1, w) ≠ 0 ↔ G (t, w) ≠ 0; rw [Gper])
  -- saturation
  let β : ContDiffBump (0 : ℂ) := ⟨c₀ / 4, c₀ / 2, by positivity, by linarith⟩
  let s : ℂ → ℂ := fun w => β w • w
  have hs : ContDiff ℝ ∞ s := β.contDiff.smul contDiff_id
  have s1 : ∀ w, ‖w‖ ≤ c₀ / 4 → s w = w := fun w hw => by
    simp only [s]; rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), one_smul]
  have s2 : ∀ w, ‖s w‖ < c₀ := fun w => by
    simp only [s]
    rcases lt_or_ge ‖w‖ (c₀ / 2) with hw | hw
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      nlinarith [β.le_one (x := w), β.nonneg (x := w), norm_nonneg w]
    · rw [β.zero_of_le_dist (by rw [dist_zero_right]; exact hw), zero_smul, norm_zero]; exact hc₀
  let Tb : ℝ × ℂ → V 1 := fun q => proj H (G (q.1, s q.2))
  have hne : ∀ q : ℝ × ℂ, G (q.1, s q.2) ≠ 0 := fun q => h1 _ _ (s2 _)
  have hTb : ContDiff ℝ ∞ Tb := by
    rw [contDiff_iff_contDiffAt]; intro q
    exact ContDiffAt.comp q (g := proj H) (f := fun q : ℝ × ℂ => G (q.1, s q.2)) (contDiffAt_aCoord_proj H hH _ (hne q)).2
      (hG.comp (contDiff_fst.prodMk (hs.comp contDiff_snd))).contDiffAt
  have Teq : ∀ t w, ‖w‖ ≤ c₀ / 4 → Tb (t, w) = proj H (P.x (P.T * t) + Nt a b t w) := fun t w hw => by
    simp only [Tb, G]; rw [s1 w hw]
  have T0 : ∀ t, Tb (t, 0) = P.x (P.T * t) := fun t => by
    rw [Teq t 0 (by rw [norm_zero]; positivity), Nt_zero, add_zero]; exact tnb_proj_self H hH (hSx _)
  have Tper : ∀ t w, Tb (t + 1, w) = Tb (t, w) := fun t w => by simp only [Tb, Gper]
  have Tlev : ∀ q, H (Tb q) = 1 := fun q => proj_mem_energySurface H hH _ (hne q)
  have D0 : ∀ t r w, fderiv ℝ Tb (t, 0) (r, w) = (r * P.T) • reeb H (P.x (P.T * t)) + Nt a b t w := by
    intro t r w
    have d := hTb.differentiable (by simp) (t, 0)
    have e1 : fderiv ℝ Tb (t, 0) (1, 0) = P.T • reeb H (P.x (P.T * t)) := by
      have a1 := ob_curve d ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℂ))) rfl
      have a2 : HasDerivAt (fun s => P.x (P.T * s)) (P.T • reeb H (P.x (P.T * t))) t :=
        (P.hasDerivAt (P.T * t)).scomp t (by simpa using (hasDerivAt_id' t).const_mul P.T)
      simp only [T0] at a1
      exact a1.unique a2
    have e2 : fderiv ℝ Tb (t, 0) (0, w) = Nt a b t w := by
      have b1 : HasDerivAt (fun s : ℝ => s • w) w 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
      have a1 := ob_curve d ((hasDerivAt_const (0 : ℝ) t).prodMk b1) (by simp)
      have b2 : HasDerivAt (fun s : ℝ => P.x (P.T * t) + s • Nt a b t w) (Nt a b t w) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Nt a b t w)).const_add (P.x (P.T * t))
      have a2 := ob_curve ((contDiffAt_aCoord_proj H hH _ (star_ne hH (hSx (P.T * t)))).2.differentiableAt (by simp)) b2 (by simp)
      rw [tnb_proj_fderiv H hH (hSx _) (Nt_xi h t w).2] at a2
      refine a1.unique (a2.congr_of_eventuallyEq ?_)
      have hc : ContinuousAt (fun s : ℝ => ‖s • w‖) 0 := by fun_prop
      filter_upwards [hc.eventually (gt_mem_nhds (by simp; positivity : ‖(0 : ℝ) • w‖ < c₀ / 4))] with s hs'
      rw [Teq _ _ (le_of_lt hs'), Nt_smul]
    have : ((r, w) : ℝ × ℂ) = r • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), w) := by simp
    rw [this, map_add, map_smul, e1, e2, smul_smul]
  have hdinj0 : ∀ t, Function.Injective (fderiv ℝ Tb (t, 0)) := fun t => by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨r, w⟩ hv
    rw [D0] at hv
    have h2 := congrArg (liouvilleCLM (P.x (P.T * t))) hv
    rw [map_add, map_smul, ka_liouvilleCLM_apply, ka_liouvilleCLM_apply, (Nt_xi h t w).1, (ka_reeb_spec H hH _ (hSx _)).2.1, map_zero, smul_eq_mul,
      mul_one, add_zero] at h2
    have h3 : r = 0 := (mul_eq_zero.1 h2).resolve_right P.T_pos.ne'
    subst h3
    rw [zero_mul, zero_smul, zero_add] at hv
    rw [Nt_inj h t hv]; rfl
  obtain ⟨c₁, hc₁, h2⟩ := ob_unif (U := {q | Function.Injective (fderiv ℝ Tb q)})
    (ContinuousLinearMap.isOpen_injective.preimage (hTb.continuous_fderiv (by simp))) hdinj0 (fun t w => by
      have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := Tb) (x := (t, w)) ((1 : ℝ), (0 : ℂ))
      have h6 : (fun q : ℝ × ℂ => Tb (q + ((1 : ℝ), (0 : ℂ)))) = Tb := funext fun q => by
        obtain ⟨t, w⟩ := q; simp only [Prod.mk_add_mk, add_zero]; exact Tper t w
      rw [h6] at h5
      simp only [Prod.mk_add_mk, add_zero] at h5
      change Function.Injective (fderiv ℝ Tb (t + 1, w)) ↔ Function.Injective (fderiv ℝ Tb (t, w))
      rw [h5])
  -- injectivity
  obtain ⟨ρ, hρ, h3⟩ := exists_eq_add_int_mul_of_proj_add_eq_of_isPrime H hH P hP
  obtain ⟨c₂, hc₂, h4⟩ := ob_unif (U := {q | ‖Nt a b q.1 q.2‖ < ρ}) (isOpen_lt (Nt_smooth h).continuous.norm continuous_const)
    (fun t => by change ‖Nt a b t 0‖ < ρ; rw [Nt_zero, norm_zero]; exact hρ) (fun t w => by change ‖Nt a b (t + 1) w‖ < ρ ↔ ‖Nt a b t w‖ < ρ; rw [Nper])
  have Nn : ∀ (n : ℤ) t w, Nt a b (t + n) w = Nt a b t w := fun n t w => by
    have hp : Function.Periodic (fun t => Nt a b t w) 1 := fun t => Nper t w
    have := hp.int_mul n t
    simpa using this
  refine ⟨Tb, min (c₀ / 4) (min c₁ c₂), by positivity, hTb, Tlev, Tper, fun t w hw => Teq t w (hw.le.trans (min_le_left _ _)), T0,
    fun t w t' w' hw hw' he => ?_, fun t w hw => h2 t w (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))), D0, ?_⟩
  · rw [Teq _ _ (hw.le.trans (min_le_left _ _)), Teq _ _ (hw'.le.trans (min_le_left _ _))] at he
    obtain ⟨j, hj, hN⟩ := h3 _ _ _ _ (Nt_xi h t w) (Nt_xi h t' w') (h4 t w (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
      (h4 t' w' (hw'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le he
    have h5 : t = t' + j := by
      have : P.T * t = P.T * (t' + j) := by rw [hj]; ring
      exact mul_left_cancel₀ P.T_pos.ne' this
    rw [h5, Nn] at hN
    exact ⟨Nt_inj' h t' hN, -j, by rw [h5]; push_cast; ring⟩
  · rintro y ⟨τ, rfl⟩ ρ' hρ'
    have hy : P.x τ = Tb (τ / P.T, 0) := by rw [T0, mul_div_cancel₀ _ P.T_pos.ne']
    obtain ⟨π, hπ, π0, π1, -⟩ := ob_loc3 hH (by simp) hTb Tlev (hdinj0 (τ / P.T))
    rw [hy]
    have hc : ContinuousAt (fun y => ‖(π y).2‖) (Tb (τ / P.T, 0)) := (continuousAt_snd.comp hπ.self_of_nhds.continuousAt).norm
    filter_upwards [π1, hc.eventually (gt_mem_nhds (by rw [π0]; simpa using hρ' : ‖(π (Tb (τ / P.T, 0))).2‖ < ρ'))] with y' a1 a2 hS
    exact ⟨(π y').1, (π y').2, a2, (a1 hS).symm⟩

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (a b : ℝ → V 1) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha1 : ∀ t, a (t + 1) = a t) (hb1 : ∀ t, b (t + 1) = b t)
    (haξ : ∀ t, IsInXi H (P.x (P.T * t)) (a t)) (hbξ : ∀ t, IsInXi H (P.x (P.T * t)) (b t))
    (hab : ∀ t, 0 < omega0 (a t) (b t)) :
    ∃ (Tb : ℝ × ℂ → V 1) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ Tb ∧ (∀ q, H (Tb q) = 1) ∧
      (∀ t w, Tb (t + 1, w) = Tb (t, w)) ∧
      (∀ t w, ‖w‖ < c → Tb (t, w) = proj H (P.x (P.T * t) + (w.re • a t + w.im • b t))) ∧
      (∀ t, Tb (t, 0) = P.x (P.T * t)) ∧
      (∀ t w t' w', ‖w‖ < c → ‖w'‖ < c → Tb (t, w) = Tb (t', w') → w = w' ∧ ∃ n : ℤ, t' = t + n) ∧
      (∀ t w, ‖w‖ < c → Function.Injective (fderiv ℝ Tb (t, w))) ∧
      (∀ t r w, fderiv ℝ Tb (t, 0) (r, w) =
        (r * P.T) • reeb H (P.x (P.T * t)) + (w.re • a t + w.im • b t)) ∧
      ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 → ∃ t w, ‖w‖ < ρ ∧ y' = Tb (t, w) :=
  by
  obtain ⟨Tb, c, h⟩ := exists_tube hH hP (a := a) (b := b) ⟨ha, hb, ha1, hb1, haξ, hbξ, hab⟩
  exact ⟨Tb, c, h.cpos, h.sm, h.lev, h.per, h.eq, h.zer, h.inj, h.dinj, h.D0, h.nhd⟩

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A tubular neighbourhood of a prime periodic Reeb orbit `P = (x, T)` on a strictly star-shaped
level `S = H⁻¹(1) ⊂ ℝ⁴`, adapted to a frame `a, b` of the contact planes along `P`. There are
`c > 0` and a smooth map `Tb : ℝ × ℂ → S`, `1`-periodic in `t`, with
`Tb (t, w) = proj H (x(Tt) + Re w • a t + Im w • b t)` for `‖w‖ < c`, which on `‖w‖ < c` is an
immersion and is injective up to integer translations of `t`. Its differential at `(t, 0)` is
`(r, w) ↦ r T R(x(Tt)) + Re w • a t + Im w • b t`, and the images of the tubes `‖w‖ < ρ` are
neighbourhoods in `S` of the points of `P`. -/
theorem exists_adapted_tube (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (a b : ℝ → V 1) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha1 : ∀ t, a (t + 1) = a t) (hb1 : ∀ t, b (t + 1) = b t)
    (haξ : ∀ t, IsInXi H (P.x (P.T * t)) (a t)) (hbξ : ∀ t, IsInXi H (P.x (P.T * t)) (b t))
    (hab : ∀ t, 0 < omega0 (a t) (b t)) :
    ∃ (Tb : ℝ × ℂ → V 1) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ Tb ∧ (∀ q, H (Tb q) = 1) ∧
      (∀ t w, Tb (t + 1, w) = Tb (t, w)) ∧
      (∀ t w, ‖w‖ < c → Tb (t, w) = proj H (P.x (P.T * t) + (w.re • a t + w.im • b t))) ∧
      (∀ t, Tb (t, 0) = P.x (P.T * t)) ∧
      (∀ t w t' w', ‖w‖ < c → ‖w'‖ < c → Tb (t, w) = Tb (t', w') → w = w' ∧ ∃ n : ℤ, t' = t + n) ∧
      (∀ t w, ‖w‖ < c → Function.Injective (fderiv ℝ Tb (t, w))) ∧
      (∀ t r w, fderiv ℝ Tb (t, 0) (r, w) =
        (r * P.T) • reeb H (P.x (P.T * t)) + (w.re • a t + w.im • b t)) ∧
      ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 → ∃ t w, ‖w‖ < ρ ∧ y' = Tb (t, w) := by
  first
  | exact _root_.solution H hH P hP a b ha hb ha1 hb1 haξ hbξ hab
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
