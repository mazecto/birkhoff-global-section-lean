import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Let `1 < p < ∞` and let `u, f ∈ L^p(ℂ)`, where `u` has compact support and `∂ₛu + i ∂ₜu = f` in the sense of
distributions. Then `u` has weak partial derivatives `uₛ, uₜ ∈ L^p(ℂ)`, and `uₛ + i uₜ = f` almost everywhere. -/
theorem exists_memLp_weakPartials_of_weak_dbar (p : ℝ) (hp : 1 < p) (u f : ℂ → ℂ)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hc : HasCompactSupport u)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        -∫ z, φ z • f z) :
    ∃ us ut : ℂ → ℂ, HasWeakPartialsOn Set.univ u us ut ∧
      MemLp us (ENNReal.ofReal p) volume ∧ MemLp ut (ENNReal.ofReal p) volume ∧
      ∀ᵐ z, us z + Complex.I * ut z = f z := by
  sorry

end JHolomorphic
