import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- A continuous `1`-periodic loop on the unit circle that is locally injective passes through every
point of the unit circle. -/
theorem exists_eq_of_locallyInjective_circleLoop (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (h1 : ∀ t, ‖γ t‖ = 1)
    (hloc : ∀ t, ∃ ε > 0, InjOn γ (ball t ε)) (y : ℂ) (hy : ‖y‖ = 1) : ∃ t, γ t = y := by
  sorry

end FiniteEnergyPlane
