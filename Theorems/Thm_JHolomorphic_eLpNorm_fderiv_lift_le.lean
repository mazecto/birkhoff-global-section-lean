import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Normed.Operator.Prod

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Let `1 ≤ p` and let `u` be `C^∞` on an open set `U ⊆ ℂ`. For `‖e‖ ≤ 1` and a compact
`K ⊆ U`, the `L^p(K)` norm of the derivative of the lift `z ↦ (u(z), Du(z) e)` is at most
`C₁ + C₂` whenever `‖Du‖_{L^p(K)} ≤ C₁` and `‖D²u‖_{L^p(K)} ≤ C₂`. -/
theorem eLpNorm_fderiv_lift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 ≤ p) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E)
    (hu : ContDiffOn ℝ ∞ u U) (e : ℂ) (he : ‖e‖ ≤ 1) (K' : Set ℂ) (hK'U : K' ⊆ U)
    (hK' : IsCompact K') (C₁ C₂ : ℝ≥0)
    (h1 : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict K') ≤ C₁)
    (h2 : eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p) (volume.restrict K') ≤ C₂) :
    eLpNorm (fderiv ℝ (fun z => (u z, fderiv ℝ u z e))) (ENNReal.ofReal p)
      (volume.restrict K') ≤ (C₁ + C₂ : ℝ≥0) := by
  sorry

end JHolomorphic
