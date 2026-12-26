import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace FiniteEnergyPlane

open Filter Topology

/-- Backward integral curves in a sublevel set of a strictly increasing function. Let `Y` be a `C¹` vector
field on a finite-dimensional real normed space with `Y x₀ = 0`, and let `Q` be a `C¹` function such that
`N = {Q ≤ q}` is compact and, at every point `x ≠ x₀` of `N`, `Q x > Q x₀` and the derivative of `Q` along
`Y` is positive. Through every `x` in `N` there is an integral curve of `Y` on `(-∞, 0]` that stays in
`{Q ≤ Q x}` and tends to `x₀` at `-∞`. -/
theorem exists_integralCurve_tendsto_atBot_of_sublevel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (Q : E → ℝ) (hQ : ContDiff ℝ 1 Q) (q : ℝ) (x₀ : E)
    (hN : IsCompact {x | Q x ≤ q}) (hY0 : Y x₀ = 0)
    (hpos : ∀ x, Q x ≤ q → x ≠ x₀ → Q x₀ < Q x ∧ 0 < fderiv ℝ Q x (Y x))
    (x : E) (hx : Q x ≤ q) :
    ∃ σ : ℝ → E, σ 0 = x ∧ Tendsto σ atBot (𝓝 x₀) ∧
      ∀ τ ≤ 0, Q (σ τ) ≤ Q x ∧ HasDerivAt σ (Y (σ τ)) τ := by
  sorry

end FiniteEnergyPlane
