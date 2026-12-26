import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace StarShapedLevel

/-- Strict star-shapedness of a level is stable under small compactly supported `C¹` perturbations: if every
ray from the origin meets `{H = 1}` exactly once, with `dH(x) x > 0` there, then the same holds for
`H + ε g` for all `ε` close to `0`. -/
theorem eventually_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H g : E → ℝ}
    (hH : ContDiff ℝ 1 H) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) = 1)
    (htr : ∀ x : E, H x = 1 → 0 < fderiv ℝ H x x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ H (r • u) + ε * g (r • u) = 1) ∧
      ∀ x : E, H x + ε * g x = 1 → 0 < fderiv ℝ (fun y => H y + ε * g y) x x := by sorry

end StarShapedLevel
