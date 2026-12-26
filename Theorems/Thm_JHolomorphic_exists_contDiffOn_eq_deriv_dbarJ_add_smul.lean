import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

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
  sorry

end JHolomorphic
