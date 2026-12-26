import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Weak partial derivatives on `U` may be changed on null subsets of `U`, as may the map
itself. -/
theorem HasWeakPartialsOn.congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} (hU : IsOpen U) {u us ut u' us' ut' : ℂ → E} (h : HasWeakPartialsOn U u us ut)
    (hu : ∀ᵐ z ∂(volume.restrict U), u z = u' z) (hs : ∀ᵐ z ∂(volume.restrict U), us z = us' z)
    (ht : ∀ᵐ z ∂(volume.restrict U), ut z = ut' z) : HasWeakPartialsOn U u' us' ut' := by
  sorry

end JHolomorphic
