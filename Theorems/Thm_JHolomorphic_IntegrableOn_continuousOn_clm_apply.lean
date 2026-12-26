import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- If `A` is a continuous family of linear maps on a compact set `K` and `f` is integrable on
`K`, then `z ↦ A(z) f(z)` is integrable on `K`. -/
theorem IntegrableOn.continuousOn_clm_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set ℂ} (hK : IsCompact K) {A : ℂ → E →L[ℝ] F}
    (hA : ContinuousOn A K) {f : ℂ → E} (hf : IntegrableOn f K) :
    IntegrableOn (fun z => A z (f z)) K := by
  sorry

end JHolomorphic
