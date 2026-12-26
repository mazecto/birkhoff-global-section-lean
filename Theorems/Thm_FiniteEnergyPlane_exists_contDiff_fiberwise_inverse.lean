import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Definitions.Def_FiniteEnergyPlane_OpenBook

section


set_option autoImplicit false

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

private theorem ob_inv_smooth (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hinj : ∀ a, Function.Injective (fderiv ℝ f a)) :
    ∃ g : F → E, ContDiff ℝ ∞ g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  let e := Equiv.ofBijective f hb
  refine ⟨e.symm, contDiff_iff_contDiffAt.2 fun y => ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := e.symm y)) (hinj _)
  have hy : f (e.symm y) = y := e.apply_symm_apply y
  rw [hy] at h3
  refine h3.congr_of_eventuallyEq ?_
  have : h.target ∈ 𝓝 y := h.open_target.mem_nhds (by
    have := h.map_source h1; rwa [h2, hy] at this)
  filter_upwards [this] with z hz
  rw [Equiv.symm_apply_eq]
  have := h.right_inv hz
  rw [h2] at this; exact this.symm

end inv
section flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end flow
/-- a smooth function on the line with positive derivative at bounded distance from the identity is bijective -/
private theorem ob_bij {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x) {C : ℝ} (hC : ∀ x, |f x - x| ≤ C) :
    Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hd).injective, fun y => ?_⟩
  have h1 := abs_le.1 (hC (y - C)); have h2 := abs_le.1 (hC (y + C))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - C ≤ y + C) hf.continuous.continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨x, hx⟩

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
  have hs : ∀ p, ContDiff ℝ ∞ fun u => f (p, u) := fun p => hf.comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ p, Function.Bijective fun u => f (p, u) := fun p => by
    obtain ⟨C, h⟩ := hC p; exact ob_bij (hs p) (hd p) h
  let F : P × ℝ → P × ℝ := fun q => (q.1, f q)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hFb : Function.Bijective F := by
    constructor
    · rintro ⟨p, u⟩ ⟨p', u'⟩ h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hb p).1 h2)
    · rintro ⟨p, w⟩
      obtain ⟨u, hu⟩ := (hb p).2 w
      exact ⟨(p, u), Prod.ext rfl hu⟩
  have hFi : ∀ a, Function.Injective (fderiv ℝ F a) := by
    rintro ⟨p, u⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ h
    have h1 : HasFDerivAt F ((ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f (p, u))) (p, u) :=
      hasFDerivAt_fst.prodMk ((hf.differentiable (by simp)) _).hasFDerivAt
    rw [h1.fderiv] at h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    simp only [ContinuousLinearMap.coe_fst'] at h2
    subst h2
    have h4 : HasDerivAt (fun u => f (p, u)) (fderiv ℝ f (p, u) (0, 1)) u :=
      ((hf.differentiable (by simp)) (p, u)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_const u p).prodMk (hasDerivAt_id u))
    have h5 := hd p u
    rw [h4.deriv] at h5
    have h6 : ((0 : P), s) = s • ((0 : P), (1 : ℝ)) := by simp
    change fderiv ℝ f (p, u) (0, s) = 0 at h3
    rw [h6, map_smul, smul_eq_mul] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · simp [h]
    · exact absurd h h5.ne'
  obtain ⟨G, hG, h1, h2⟩ := ob_inv_smooth rfl hF hFb hFi
  have h3 : ∀ p w, (G (p, w)).1 = p := fun p w => congrArg Prod.fst (h2 (p, w))
  refine ⟨fun q => (G q).2, contDiff_snd.comp hG, fun p w => ?_, fun p u => congrArg Prod.snd (h1 (p, u))⟩
  have h4 := congrArg Prod.snd (h2 (p, w))
  change f (G (p, w)) = w at h4
  rwa [← Prod.mk.eta (p := G (p, w)), h3] at h4

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p u, 0 < deriv (fun u => f (p, u)) u) (hC : ∀ p, ∃ C, ∀ u, |f (p, u) - u| ≤ C) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p w, f (p, g (p, w)) = w) ∧ ∀ p u, g (p, f (p, u)) = u :=
  ob_fibre_inv hf hd hC

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `f : P × ℝ → ℝ` be smooth, `P` a finite-dimensional real normed space, such that every
`f (p, ·)` has positive derivative and bounded distance from the identity. Then the fibrewise
inverse of `f` exists and is smooth in both variables. -/
theorem exists_contDiff_fiberwise_inverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p u, 0 < deriv (fun u => f (p, u)) u) (hC : ∀ p, ∃ C, ∀ u, |f (p, u) - u| ≤ C) :
    ∃ g : P × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p w, f (p, g (p, w)) = w) ∧ ∀ p u, g (p, f (p, u)) = u := by
  first
  | exact _root_.solution hf hd hC
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
