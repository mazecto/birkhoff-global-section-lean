import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **The `∂̄`-equation near a puncture, up to an `L⁴`-bounded error.** Take `L⁴` norms for the
scale-invariant measure `|z|⁻² dA` on `ℂ`. For some `C`, every smooth `h : ℂ → ℂ` with support in the
punctured unit disk `{0 < |z| < 1}` admits a smooth `ζ` with support in `{0 < |z| < 4}` such that
`‖ζ‖, ‖|z| Dζ‖ ≤ C ‖|z| h‖`, `‖|z|² D²ζ‖ ≤ C (‖|z| h‖ + ‖|z|² Dh‖)`, and whose error `r = ∂̄ζ - h`,
`∂̄ = ∂ₛ + i ∂ₜ`, satisfies `‖|z| r‖, ‖|z|² Dr‖ ≤ C ‖|z| h‖`. -/
theorem exists_dbar_sub_le_punctured_plane :
    let ν : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)
    ∃ C : ℝ≥0, ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → tsupport h ⊆ ball 0 1 \ {0} →
      ∃ ζ : ℂ → ℂ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ ball 0 4 \ {0} ∧
        eLpNorm ζ 4 ν ≤ C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ * ‖fderiv ℝ ζ z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 ζ z‖) 4 ν ≤
          C * (eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν +
            eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ h z‖) 4 ν) ∧
        eLpNorm (fun z => ‖z‖ * ‖dbar ζ z - h z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν ∧
        eLpNorm (fun z => ‖z‖ ^ 2 * ‖fderiv ℝ (fun y => dbar ζ y - h y) z‖) 4 ν ≤
          C * eLpNorm (fun z => ‖z‖ * ‖h z‖) 4 ν := by
  sorry

end DbarRegularity
