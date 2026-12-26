import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- The product of a `Cⁿ` function with closed support in an open set `U` and a function that
is `Cⁿ` on `U` is `Cⁿ` on all of `ℂ`. -/
theorem contDiff_mul_of_tsupport_subset {U : Set ℂ} (hU : IsOpen U) {n : ℕ∞} {φ a : ℂ → ℝ}
    (hφ : ContDiff ℝ n φ) (hφU : tsupport φ ⊆ U) (ha : ContDiffOn ℝ n a U) :
    ContDiff ℝ n (fun z => φ z * a z) := by
  sorry

end JHolomorphic
