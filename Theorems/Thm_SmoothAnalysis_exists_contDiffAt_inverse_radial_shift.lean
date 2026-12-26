import Mathlib

open scoped ContDiff

namespace SmoothAnalysis

/-- For a smooth radial cut-off `χ` with slope at most `11/3`, the map `n ↦ n + χ(|n|) q` of the plane has an inverse that is smooth jointly in
the value and in the shift `q`, for `|q| < 1/5`. -/
theorem exists_contDiffAt_inverse_radial_shift {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hb : ∀ t, |deriv χ t| ≤ 11 / 3)
    (h1 : ∀ t ≤ 1 / 10, χ t = 1) (h01 : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1) :
    ∃ N : ℂ × ℂ → ℂ, (∀ v q, ‖q‖ < 1 / 5 → N (v, q) + χ ‖N (v, q)‖ * q = v) ∧ (∀ n q : ℂ, ‖q‖ < 1 / 5 → N (n + χ ‖n‖ * q, q) = n) ∧
      ∀ v q, ‖q‖ < 1 / 5 → ContDiffAt ℝ ∞ N (v, q) := by sorry

end SmoothAnalysis
