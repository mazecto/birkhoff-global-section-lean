import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace JHolomorphic

open Metric
open scoped ContDiff

/-- `∂̄_J` of a section in a chart extends smoothly to the closed disk. Let `Φ : ℂ × E → E` be smooth on
`D̄ × B(0, r)`, let `J` be smooth on an open set `O ⊆ E`, and let `ξ` be smooth on `D̄` with
`ξ z ∈ B(0, r)` and `Φ (z, ξ z) ∈ O` for `z ∈ D̄`. Then there is a map `g` smooth on `D̄` that agrees on
the open disk with `∂̄_J (w ↦ Φ (w, ξ w))`. -/
theorem exists_contDiffOn_eq_dbarJ_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O) (r : ℝ)
    (Φ : ℂ × E → E) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r))
    (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξr : ∀ z ∈ closedBall (0 : ℂ) 1, ξ z ∈ ball (0 : E) r)
    (hξO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, ξ z) ∈ O) :
    ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z = dbarJ J (fun w => Φ (w, ξ w)) z := by
  sorry

end JHolomorphic
