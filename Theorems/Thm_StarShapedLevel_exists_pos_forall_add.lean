import Mathlib

open Filter Topology Set Metric
open scoped ContDiff

namespace StarShapedLevel

/-- Strict star-shapedness of a level is an open condition, uniformly for perturbations supported in a
fixed compact set `B`: there is `δ > 0` such that `H + h` is again strictly star-shaped at the level `1` for
every `C¹` function `h` that vanishes off `B` and satisfies `|h| ≤ δ`, `‖dh‖ ≤ δ`. -/
theorem exists_pos_forall_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) {B : Set E} (hB : IsCompact B) :
    ∃ δ > 0, ∀ h : E → ℝ, ContDiff ℝ 1 h → (∀ y ∉ B, h y = 0) →
      (∀ y, ‖h y‖ ≤ δ ∧ ‖fderiv ℝ h y‖ ≤ δ) →
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + h (r • u) = 1) ∧
      ∀ x : E, H x + h x = 1 → 0 < fderiv ℝ (fun y => H y + h y) x x := by sorry

end StarShapedLevel
