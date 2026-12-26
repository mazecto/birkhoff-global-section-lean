import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace JHolomorphic

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Weak Leibniz rule: if `w` has weak partials `wₛ`, `wₜ` on an open set `U` and `A` is a `C¹`
family of linear maps on `U`, then `z ↦ A(z) w(z)` has weak partials
`(∂ₛA) w + A wₛ` and `(∂ₜA) w + A wₜ` on `U`. -/
theorem HasWeakPartialsOn.clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set ℂ} (hU : IsOpen U) {A : ℂ → E →L[ℝ] F} (hA : ContDiffOn ℝ 1 A U)
    {w ws wt : ℂ → E} (hw : HasWeakPartialsOn U w ws wt)
    (hint : ∀ K ⊆ U, IsCompact K →
      IntegrableOn w K ∧ IntegrableOn ws K ∧ IntegrableOn wt K) :
    HasWeakPartialsOn U (fun z => A z (w z)) (fun z => fderiv ℝ A z 1 (w z) + A z (ws z))
      (fun z => fderiv ℝ A z Complex.I (w z) + A z (wt z)) := by
  sorry

end JHolomorphic
