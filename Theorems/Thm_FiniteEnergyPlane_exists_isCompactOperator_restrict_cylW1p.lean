import Definitions.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Rellich's theorem away from the punctures.** For a finite set `Γ₀` and `r > 0`, the map which sends the weighted
jet `(g, w Dg) ∈ cylW1p Γ₀` to the restriction of `g` to the points of the unit disk at distance at least `r` from
`Γ₀` (extended by `0`) is a compact operator with values in `L⁴` of `cylDiskMeasure Γ₀`. -/
theorem exists_isCompactOperator_restrict_cylW1p (Γ₀ : Finset ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ K : cylW1p Γ₀ →L[ℝ] CylLp Γ₀ ℂ, IsCompactOperator K ∧ ∀ g : cylW1p Γ₀,
      ⇑(K g) =ᵐ[cylDiskMeasure Γ₀] {z : ℂ | ∀ w ∈ Γ₀, r ≤ ‖z - w‖}.indicator ⇑(g : CylJet1 Γ₀).1 := by
  sorry

end FiniteEnergyPlane
