import Mathlib

open scoped ContDiff

namespace CurveTheory

/-- A smooth nowhere vanishing plane curve that turns clockwise at a uniform rate is on the positive real axis at arbitrarily late and at
arbitrarily early times. -/
theorem exists_positive_real_times {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, HasDerivAt w (w' t) t) (h0 : ∀ t, w t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ t, (starRingEnd ℂ (w t) * w' t).im ≤ -(ε * ‖w t‖ ^ 2)) (R : ℝ) :
    (∃ t, R < t ∧ ∃ r : ℝ, 0 < r ∧ w t = r) ∧ ∃ t, t < R ∧ ∃ r : ℝ, 0 < r ∧ w t = r := by sorry

end CurveTheory
