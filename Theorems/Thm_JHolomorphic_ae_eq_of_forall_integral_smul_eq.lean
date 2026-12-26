import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Two maps that are integrable on every compact subset of an open set `U` and have the same
integrals against every real `C^∞` function with compact support in `U` agree almost everywhere
on `U`. -/
theorem ae_eq_of_forall_integral_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {f f' : ℂ → E}
    (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K)
    (hf' : ∀ K ⊆ U, IsCompact K → IntegrableOn f' K)
    (hφ : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, φ z • f z = ∫ z, φ z • f' z) :
    ∀ᵐ z ∂(volume.restrict U), f z = f' z := by
  sorry

end JHolomorphic
