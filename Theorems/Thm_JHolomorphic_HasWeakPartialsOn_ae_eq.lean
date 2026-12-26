import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Weak partial derivatives on an open set are unique almost everywhere. -/
theorem HasWeakPartialsOn.ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {u us ut us' ut' : ℂ → E}
    (h : HasWeakPartialsOn U u us ut) (h' : HasWeakPartialsOn U u us' ut')
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn us K ∧ IntegrableOn ut K ∧ IntegrableOn us' K ∧ IntegrableOn ut' K) :
    ∀ᵐ z ∂(volume.restrict U), us z = us' z ∧ ut z = ut' z := by
  sorry

end JHolomorphic
