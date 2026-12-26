import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- **Smooth maps with weighted `L⁴` 1-jet lie in the cylindrical `W^{1,4}`.** If `g : ℂ → ℂ` is
smooth on `B_R \ Γ₀` for some `R > 1`, and both `g` and `cylWeight Γ₀ • Dg` are in `L⁴` of
`cylDiskMeasure Γ₀`, then the weighted 1-jet `cylJet1 Γ₀ g` lies in `cylW1p Γ₀`. -/
theorem cylJet1_mem_cylW1p_of_memLp (Γ₀ : Finset ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (h0 : MemLp g 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀)) :
    cylJet1 Γ₀ g ∈ cylW1p Γ₀ := by
  sorry

end FiniteEnergyPlane
