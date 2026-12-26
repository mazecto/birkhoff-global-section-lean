import Mathlib

open scoped ContDiff

namespace CurveTheory

/-- A nonvanishing plane curve with `z' = g z`, `g` smooth and `Im g ≥ c > 0`, has a polar angle that is a homeomorphism of the line with
derivative `Im g` and smooth inverse. -/
theorem exists_homeomorph_polar_angle {z g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hz : ∀ t, HasDerivAt z (g t * z t) t) (h0 : z 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (hi : ∀ t, c ≤ (g t).im) :
    ∃ (θ : ℝ ≃ₜ ℝ) (R : ℝ → ℝ), (∀ t, 0 < R t ∧ z t = R t * Complex.exp (θ t * Complex.I)) ∧ (∀ t, HasDerivAt θ (g t).im t) ∧
      ContDiff ℝ ∞ θ.symm := by sorry

end CurveTheory
