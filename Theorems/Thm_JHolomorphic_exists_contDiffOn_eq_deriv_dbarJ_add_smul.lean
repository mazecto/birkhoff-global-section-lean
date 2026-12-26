import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul

section




namespace JHolomorphic

open Metric
open scoped ContDiff

private theorem exists_contDiffOn_eq_deriv_dbarJ_add_smul_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (u η : ℂ → E) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (huO : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ O) (hη : ContDiffOn ℝ ∞ η (closedBall 0 1)) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  set D : Set ℂ := closedBall 0 1 with hD
  have hU : UniqueDiffOn ℝ D := by
    refine uniqueDiffOn_convex (convex_closedBall _ _) ?_
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have hdu : ContDiffOn ℝ ∞ (fderivWithin ℝ u D) D :=
    hu.fderivWithin hU (by first | exact le_rfl | simp | rfl | exact_mod_cast le_rfl)
  have hdη : ContDiffOn ℝ ∞ (fderivWithin ℝ η D) D :=
    hη.fderivWithin hU (by first | exact le_rfl | simp | rfl | exact_mod_cast le_rfl)
  have hJu : ContDiffOn ℝ ∞ (fun w => J (u w)) D := hJ.comp hu (fun w hw => huO w hw)
  have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) O :=
    hJ.fderiv_of_isOpen hO (by first | exact le_rfl | simp | rfl | exact_mod_cast le_rfl)
  have hdJu : ContDiffOn ℝ ∞ (fun w => fderiv ℝ J (u w)) D := hdJ.comp hu (fun w hw => huO w hw)
  refine ⟨fun z => fderivWithin ℝ η D z 1 + J (u z) (fderivWithin ℝ η D z Complex.I) +
    fderiv ℝ J (u z) (η z) (fderivWithin ℝ u D z Complex.I), ?_, ?_⟩
  · exact ((hdη.clm_apply contDiffOn_const).add
      (hJu.clm_apply (hdη.clm_apply contDiffOn_const))).add
      ((hdJu.clm_apply hη).clm_apply (hdu.clm_apply contDiffOn_const))
  · intro z hz
    have hn : D ∈ nhds z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hzD : z ∈ D := ball_subset_closedBall hz
    have hud : DifferentiableAt ℝ u z :=
      (hu.differentiableOn (by simp) z hzD).differentiableAt hn
    have hηd : DifferentiableAt ℝ η z :=
      (hη.differentiableOn (by simp) z hzD).differentiableAt hn
    have hJd : DifferentiableAt ℝ J (u z) :=
      (hJ.contDiffAt (hO.mem_nhds (huO z hzD))).differentiableAt (by simp)
    rw [(hasDerivAt_dbarJ_add_smul J u η z hud hηd hJd).deriv]
    simp only [fderivWithin_of_mem_nhds hn]

end JHolomorphic

open JHolomorphic

open Metric
open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (u η : ℂ → E) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (huO : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ O) (hη : ContDiffOn ℝ ∞ η (closedBall 0 1)) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 :=
  exists_contDiffOn_eq_deriv_dbarJ_add_smul_aux J O hO hJ u η hu huO hη

end

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- The linearized operator `η ↦ d/dτ|₀ ∂̄_J (u + τ η)` of a map smooth on the closed unit disk extends
smoothly to the closed disk. Let `J` be smooth on an open set `O ⊆ E` and let `u`, `η` be smooth on
`D̄` with `u z ∈ O` for `z ∈ D̄`. Then there is a map `g` smooth on `D̄` that agrees on the open disk
with `z ↦ d/dτ|₀ ∂̄_J (u + τ η) z`. -/
theorem exists_contDiffOn_eq_deriv_dbarJ_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (u η : ℂ → E) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (huO : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ O) (hη : ContDiffOn ℝ ∞ η (closedBall 0 1)) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = deriv (fun τ : ℝ => dbarJ J (u + τ • η) z) 0 := by
  first
  | exact _root_.solution J O hO hJ u η hu huO hη
  | (apply _root_.solution <;> assumption)

end JHolomorphic
