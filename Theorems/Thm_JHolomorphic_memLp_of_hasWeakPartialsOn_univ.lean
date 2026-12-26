import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Sobolev embedding in the plane for `p < 2`: let `1 ≤ p < 2` and `1/q = 1/p - 1/2`. If `u : ℂ → E` has compact
support and `u` and its weak partial derivatives on `ℂ` lie in `L^p(ℂ)`, then `u ∈ L^q(ℂ)`. -/
theorem memLp_of_hasWeakPartialsOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p q : ℝ) (hp : 1 ≤ p) (hq : 0 < q) (hpq : q⁻¹ = p⁻¹ - 2⁻¹)
    (u us ut : ℂ → E) (hc : HasCompactSupport u) (h : HasWeakPartialsOn Set.univ u us ut)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hs : MemLp us (ENNReal.ofReal p) volume)
    (ht : MemLp ut (ENNReal.ofReal p) volume) :
    MemLp u (ENNReal.ofReal q) volume := by
  sorry

end JHolomorphic
