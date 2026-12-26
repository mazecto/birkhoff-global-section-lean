import Mathlib
import Definitions.Def_HunterPDE_Harmonic_MeanValue
import Definitions.Def_HunterPDE_Harmonic_Subharmonic

open MeasureTheory

namespace HunterPDE.Harmonic

/-- Theorem 2.5 of Hunter, *Notes on PDEs* (revised 6/18/2014), p. 22: let `Ω ⊆ ℝⁿ` be open,
`B_r(x) ⋐ Ω` (the closed ball lies in `Ω`, `r > 0`) and `u ∈ C²(Ω)`. If `u` is subharmonic in `Ω`
(`Δu ≥ 0`), then `u(x)` is at most its average over the ball `B_r(x)` and at most its average over
the sphere `∂B_r(x)` (2.5); if `u` is superharmonic in `Ω` (`Δu ≤ 0`), both inequalities are
reversed (2.6). The `C²` hypothesis is part of `IsSubharmonicOn` / `IsSuperharmonicOn`
(Definition 2.4). `n ≥ 1`, so that the sphere is nonempty. -/
theorem mean_value_inequality {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall x r ⊆ Ω) :
    (IsSubharmonicOn Ω u →
        u x ≤ (⨍ y in Metric.ball x r, u y) ∧ u x ≤ sphereAverage u x r) ∧
      (IsSuperharmonicOn Ω u →
        (⨍ y in Metric.ball x r, u y) ≤ u x ∧ sphereAverage u x r ≤ u x) := by sorry

end HunterPDE.Harmonic
