import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- **Scaled sup bound on a disc in terms of `L⁴` norms.** There is a constant `C` such that for
every disc `B(c, r) ⊂ ℂ`, every `C¹` map `g : ℂ → E` on it and every `z ∈ B(c, r)`,
`r² ‖g z‖⁴ ≤ C (∫_B ‖g‖⁴ + r⁴ ∫_B ‖Dg‖⁴)`. -/
theorem enorm_pow_four_le_lintegral_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball c r) →
      ∀ z ∈ ball c r, ENNReal.ofReal (r ^ 2) * ‖g z‖ₑ ^ 4 ≤
        ENNReal.ofReal C * ((∫⁻ y in ball c r, ‖g y‖ₑ ^ 4) +
          ENNReal.ofReal (r ^ 4) * ∫⁻ y in ball c r, ‖fderiv ℝ g y‖ₑ ^ 4) := by
  sorry

end FiniteEnergyPlane
