import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation on a punctured disk with real boundary values, up to an `L⁴`-bounded error.** Let
`Γ₀` be a finite subset of the open unit disk, `w = cylWeight Γ₀`, and take `L⁴` norms for
`cylDiskMeasure Γ₀`. For some `C`, every smooth `h : ℂ → ℂ` vanishing near `Γ₀` admits a smooth `ζ`, real
on the unit circle and vanishing near `Γ₀`, with `‖ζ‖, ‖w Dζ‖ ≤ C ‖w h‖`,
`‖w² D²ζ‖ ≤ C (‖w h‖ + ‖w² Dh‖)`, and whose error `r = (∂ₛζ + i ∂ₜζ) - h` satisfies
`‖w r‖, ‖w² Dr‖ ≤ C ‖w h‖`. -/
theorem exists_cylTestSections_dbar_sub_le (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ C : ℝ≥0, ∀ h ∈ cylTestMaps Γ₀, ∃ ζ ∈ cylTestSections Γ₀,
      eLpNorm ζ 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖fderiv ℝ ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * (eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) +
          eLpNorm (fun z => cylWeight Γ₀ z ^ 2 * ‖fderiv ℝ h z‖) 4 (cylDiskMeasure Γ₀)) ∧
      eLpNorm (fun z => cylWeight Γ₀ z * ‖DbarRegularity.dbar ζ z - h z‖) 4
          (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) ∧
      eLpNorm (fun z => cylWeight Γ₀ z ^ 2 *
          ‖fderiv ℝ (fun y => DbarRegularity.dbar ζ y - h y) z‖) 4 (cylDiskMeasure Γ₀) ≤
        C * eLpNorm (fun z => cylWeight Γ₀ z * ‖h z‖) 4 (cylDiskMeasure Γ₀) := by
  sorry

end FiniteEnergyPlane
