import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Every function `f : ℂ → F` into a real Banach space that is smooth on the closed unit disk
agrees there with a smooth compactly supported function on `ℂ`. -/
theorem exists_contDiff_hasCompactSupport_eqOn_closedBall {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : ℂ → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
