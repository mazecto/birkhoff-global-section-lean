import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace JHolomorphic

open MeasureTheory Metric

/-- Let `p > 2`. There is a constant `C` such that for every disc `B(c, r) ⊆ ℂ` and every `C¹` map
`g : ℂ → E` into a complete real normed space with `tsupport g ⊆ B(c, r)`, one has
`‖g(z)‖ ≤ C r^{1-2/p} (‖∂ₛg‖_{L^p} + ‖∂ₜg‖_{L^p})` for every `z ∈ ℂ`. -/
theorem enorm_le_of_contDiff_tsupport_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiff ℝ 1 g →
      tsupport g ⊆ ball c r → ∀ z, ‖g z‖ₑ ≤ ENNReal.ofReal (C * r ^ (1 - 2 / p)) *
        (eLpNorm (fun y => fderiv ℝ g y 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun y => fderiv ℝ g y Complex.I) (ENNReal.ofReal p) volume) := by
  sorry

end JHolomorphic
