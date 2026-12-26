import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A directional derivative `z ↦ Dφ(z) v` of a real `C^∞` function `φ` with compact support in
`U` is again a real `C^∞` function with compact support in `U`. -/
theorem fderiv_apply_isTestFunction {U : Set ℂ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) (v : ℂ) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ φ z v) ∧ HasCompactSupport (fun z => fderiv ℝ φ z v) ∧
      tsupport (fun z => fderiv ℝ φ z v) ⊆ U := by
  sorry

end JHolomorphic
