import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Smooth sections with weighted `L⁴` 2-jet lie in the cylindrical `W^{2,4}`.** If `v : ℂ → ℂ` is
smooth on `B_R \ Γ₀` for some `R > 1` and real on the unit circle, and if `v`, `cylWeight Γ₀ • Dv` and
`cylWeight Γ₀ ^ 2 • D²v` are in `L⁴` of `cylDiskMeasure Γ₀`, then the weighted 2-jet `cylJet2 Γ₀ v`
lies in `cylW2p Γ₀`. -/
theorem cylJet2_mem_cylW2p_of_memLp (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (R : ℝ) (hR : 1 < R)
    (hv : ContDiffOn ℝ ∞ v (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)))
    (hreal : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀)) :
    cylJet2 Γ₀ v ∈ cylW2p Γ₀ := by
  sorry

end FiniteEnergyPlane
