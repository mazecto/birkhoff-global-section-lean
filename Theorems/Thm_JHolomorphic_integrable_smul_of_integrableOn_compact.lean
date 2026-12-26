import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A real function that is continuous on `U` and has compact support in `U`, times a map that is
integrable on every compact subset of `U`, is integrable on `ℂ`. -/
theorem integrable_smul_of_integrableOn_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set ℂ} {f : ℂ → E} (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K)
    {g : ℂ → ℝ} (hg : ContinuousOn g U) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    Integrable (fun z => g z • f z) := by
  sorry

end JHolomorphic
