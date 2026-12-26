import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set
open scoped Real

/-- A nondegenerate end extends continuously to the puncture in polar coordinates. Let `H` be a
strictly star-shaped level, `u` continuous and nonvanishing on the punctured closed disk of radius
`r > 0` about `z`, and asymptotic along `cylEndAt z` to the orbit `Q` with sign `ε` in the sense of
`IsNondegenerateEnd`. Then the map
`(ρ, t) ↦ (aCoord H (u (cwLoop z ρ t)) + ε T log ρ / (2π), proj H (u (cwLoop z ρ t)))`, `0 < ρ ≤ r`,
agrees with a function that is continuous on `[0, r] × ℝ`. -/
theorem exists_continuousOn_endExtension_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall z r \ {z})) (hu0 : ∀ w ∈ closedBall z r \ {z}, u w ≠ 0)
    (Q : ReebOrbit H) (ε : ℝ) (hQ : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ g : ℝ × ℝ → ℝ × V n, ContinuousOn g (Icc 0 r ×ˢ univ) ∧
      ∀ ρ ∈ Ioc 0 r, ∀ t : ℝ, g (ρ, t) =
        (aCoord H (u (cwLoop z ρ t)) + ε * Q.T * Real.log ρ / (2 * π),
          proj H (u (cwLoop z ρ t))) := by
  sorry

end FiniteEnergyPlane
