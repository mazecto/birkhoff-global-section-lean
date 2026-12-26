import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Support

namespace FiniteEnergyPlane

open Set Filter Topology

/-- There is a `C¹` function `φ : ℝ → ℝ` with values in `[0, 1]`, equal to `1` on `(-∞, 1/4]`
and to `0` on `[3/4, ∞)`, with `φ' ≤ 0` everywhere, `φ' = 0` on `(3/4, ∞)`, and `φ'` bounded. -/
theorem exists_cutoff : ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ t, t ≤ 1 / 4 → φ t = 1) ∧
    (∀ t, 3 / 4 ≤ t → φ t = 0) ∧ (∀ t, 0 ≤ φ t ∧ φ t ≤ 1) ∧ (∀ t, deriv φ t ≤ 0) ∧
    (∀ t, 3 / 4 < t → deriv φ t = 0) ∧ ∃ M, ∀ t, |deriv φ t| ≤ M := by
  sorry

end FiniteEnergyPlane
