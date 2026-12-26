import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- **A section with vanishing fibre defect is a zero of the graph Cauchy–Riemann map.** Let
`v : ℂ → ℂ` be smooth off the finite set `Γ₀`, with weighted 2-jet in `L⁴` of `cylDiskMeasure Γ₀`. If
the fibre defect `graphDbarPoint Φ Jt (z, v z, Dv z)` vanishes at every point of the open unit disk
off `Γ₀`, then `graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0`. -/
theorem graphDbarMap_cylJet2_eq_zero (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ)
    (h0 : MemLp v 4 (cylDiskMeasure Γ₀))
    (h1 : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀))
    (h2 : MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀))
    (hG : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0) :
    graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0 := by
  sorry

end FiniteEnergyPlane
