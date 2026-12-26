import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **Local solutions of the `∂̄`-equation up to an `L^p`-bounded error.** Let `K ⊆ U ⊆ ℂ` with `K` compact
and `U` open, and `2 < p < ∞`. There is `C` such that every smooth `f : ℂ → ℂ` supported in `K` admits a
smooth `φ` with compact support in `U` such that `‖φ‖_p, ‖Dφ‖_p ≤ C ‖f‖_p`,
`‖D²φ‖_p ≤ C (‖f‖_p + ‖Df‖_p)`, and `r = ∂̄φ - f` satisfies `‖r‖_p, ‖Dr‖_p ≤ C ‖f‖_p`. Here
`∂̄ = ∂ₛ + i ∂ₜ`. -/
theorem exists_dbar_sub_le_of_isCompact (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        eLpNorm φ (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (iteratedFDeriv ℝ 2 φ) (ENNReal.ofReal p) volume ≤
          C * (eLpNorm f (ENNReal.ofReal p) volume +
            eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume) ∧
        eLpNorm (fun z => dbar φ z - f z) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ (fun z => dbar φ z - f z)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end DbarRegularity
