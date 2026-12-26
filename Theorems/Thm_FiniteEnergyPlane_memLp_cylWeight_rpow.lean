import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ENNReal

/-- Positive real powers of the weight `cylWeight Γ₀ z = ∏_{w ∈ Γ₀} |z - w|` lie in
`L⁴(cylDiskMeasure Γ₀)`, the `L⁴` space of the unit disk with density `cylWeight Γ₀⁻²`. So
`C · cylWeight Γ₀ ^ β` (`β > 0`) is an `L⁴` dominating function for maps on the punctured disk
that decay like a positive power of the distance to `Γ₀`. -/
theorem memLp_cylWeight_rpow (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    MemLp (fun z => cylWeight Γ₀ z ^ β) 4 (cylDiskMeasure Γ₀) := by
  sorry

end FiniteEnergyPlane
