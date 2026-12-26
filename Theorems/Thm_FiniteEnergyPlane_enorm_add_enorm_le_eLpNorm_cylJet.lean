import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- **Pointwise bound by the cylindrical `W^{2,4}` norms.** For a finite set `Γ₀` of punctures in
the open unit disk there is `C ≥ 0` such that every map `v : ℂ → ℂ` that is `C²` on the punctured
open disk satisfies, at every point `z` of the punctured disk, with `w = cylWeight Γ₀` and the
measure `cylDiskMeasure Γ₀`,
`‖v z‖ + ‖w z • D v z‖ ≤ C (‖v‖_{L⁴} + ‖w • D v‖_{L⁴} + ‖w² • D² v‖_{L⁴})`. -/
theorem enorm_add_enorm_le_eLpNorm_cylJet (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ → ℂ, ContDiffOn ℝ 2 v (ball 0 1 \ (Γ₀ : Set ℂ)) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖v z‖ₑ + ‖cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z‖ₑ ≤ ENNReal.ofReal C *
          (eLpNorm v 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y • iteratedFDeriv ℝ 1 v y) 4 (cylDiskMeasure Γ₀) +
            eLpNorm (fun y => cylWeight Γ₀ y ^ 2 • iteratedFDeriv ℝ 2 v y) 4
              (cylDiskMeasure Γ₀)) := by
  sorry

end FiniteEnergyPlane
