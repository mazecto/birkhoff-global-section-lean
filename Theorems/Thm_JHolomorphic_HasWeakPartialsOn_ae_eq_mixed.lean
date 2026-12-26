import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Weak mixed partial derivatives agree: if `u` has weak partials `uₛ`, `uₜ` on an open set `U`,
and these have weak partials `(uₛₛ, uₛₜ)` and `(uₜₛ, uₜₜ)`, then `uₛₜ = uₜₛ` almost everywhere
on `U`. -/
theorem HasWeakPartialsOn.ae_eq_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {u us ut uss ust uts utt : ℂ → E}
    (h : HasWeakPartialsOn U u us ut) (hs : HasWeakPartialsOn U us uss ust)
    (ht : HasWeakPartialsOn U ut uts utt)
    (hint : ∀ K ⊆ U, IsCompact K → IntegrableOn ust K ∧ IntegrableOn uts K) :
    ∀ᵐ z ∂(volume.restrict U), ust z = uts z := by
  sorry

end JHolomorphic
