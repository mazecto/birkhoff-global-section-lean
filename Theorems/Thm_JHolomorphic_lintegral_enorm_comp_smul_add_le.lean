import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace JHolomorphic

open MeasureTheory Metric

/-- Let `μ` be an additive Haar measure on `ℂ`, `1 ≤ p`, `F : ℂ → E` a.e. strongly measurable,
`s > 0`, `a ∈ ℂ` and `S ⊆ ℂ`. Then `∫_S ‖F(s w + a)‖ dμ(w) ≤ s^{-2/p} ‖F‖_{L^p(μ)} μ(S)^{1-1/p}`. -/
theorem lintegral_enorm_comp_smul_add_le {E : Type*} [NormedAddCommGroup E]
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 ≤ p) {F : ℂ → E}
    (hF : AEStronglyMeasurable F μ) {s : ℝ} (hs : 0 < s) (a : ℂ) (S : Set ℂ) :
    ∫⁻ w in S, ‖F (s • w + a)‖ₑ ∂μ ≤
      ENNReal.ofReal (s ^ (-2 / p)) * eLpNorm F (ENNReal.ofReal p) μ * μ S ^ (1 - 1 / p) := by
  sorry

end JHolomorphic
