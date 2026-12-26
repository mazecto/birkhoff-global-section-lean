import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Weak partial derivatives across a point. Let `U ⊆ ℂ` be open, `z₀ ∈ U`, and `u` continuous on
`U` and `C¹` on `U \ {z₀}`, with `∫_U ‖Du‖^p < ∞` for some `p ≥ 1`. Then the classical partial
derivatives `Du(z) 1` and `Du(z) i` are weak partial derivatives of `u` on all of `U`, and both lie
in `L^p(U)`. -/
theorem HasWeakPartialsOn.of_contDiffOn_diff_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) {u : ℂ → E} (hc : ContinuousOn u U) (hu : ContDiffOn ℝ 1 u (U \ {z₀}))
    {p : ℝ} (hp : 1 ≤ p) (hint : ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ p) < ⊤) :
    HasWeakPartialsOn U u (fun z => fderiv ℝ u z 1) (fun z => fderiv ℝ u z Complex.I) ∧
      MemLp (fun z => fderiv ℝ u z 1) (ENNReal.ofReal p) (volume.restrict U) ∧
      MemLp (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p) (volume.restrict U) := by
  sorry

end JHolomorphic
