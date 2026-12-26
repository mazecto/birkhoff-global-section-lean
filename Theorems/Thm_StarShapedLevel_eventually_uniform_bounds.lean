import Mathlib

open Filter Topology Set
open scoped ContDiff NNReal

namespace StarShapedLevel

/-- Let `H` and `Hs k` have strictly star-shaped levels `{H = 1}` and `Hs k → H` in `C¹_loc`. Then for large
`k` the levels `{Hs k = 1}` lie in one annulus `a ≤ ‖x‖ ≤ b`, `0 < a`, and `d(Hs k)(x) x ≥ c > 0` on them. -/
theorem eventually_uniform_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : E → ℝ} (hH : ContDiff ℝ 1 H)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x)
    {Hs : ℕ → E → ℝ} (hHs : ∀ k, Differentiable ℝ (Hs k))
    (hrays : ∀ k, ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ Hs k (r • u) = 1)
    (htrs : ∀ k, ∀ x : E, Hs k x = 1 → 0 < fderiv ℝ (Hs k) x x)
    (h0 : TendstoLocallyUniformly Hs H atTop)
    (h1 : TendstoLocallyUniformly (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) atTop) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ k in atTop, ∀ x : E, Hs k x = 1 →
      a ≤ ‖x‖ ∧ ‖x‖ ≤ b ∧ c ≤ fderiv ℝ (Hs k) x x := by sorry

end StarShapedLevel
