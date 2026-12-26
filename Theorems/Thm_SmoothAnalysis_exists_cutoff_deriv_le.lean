import Mathlib

open scoped ContDiff

namespace SmoothAnalysis

/-- A smooth cut-off from `1` to `0` between `1/10` and `2/5` whose slope is at most `11/3`, that is `11/10` times the slope of the linear one. -/
theorem exists_cutoff_deriv_le : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t, |deriv χ t| ≤ 11 / 3) ∧
    (∀ t ≤ 1 / 10, χ t = 1 ∧ deriv χ t = 0) ∧ (∀ t, 2 / 5 ≤ t → χ t = 0) ∧
    (∀ t ≤ 2 / 5, χ t ≤ 11 / 3 * (2 / 5 - t)) ∧ (∀ t, 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ t) := by sorry

end SmoothAnalysis
