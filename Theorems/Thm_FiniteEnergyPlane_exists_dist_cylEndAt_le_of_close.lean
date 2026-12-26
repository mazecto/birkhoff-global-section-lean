import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Uniform closeness on a whole cylindrical end. Let `f₀` be continuous on `0 < |w - z₀| ≤ r` with
values in `ℝ × E` and `f₀(z₀ + e^{-2π(s+it)}) - (-Ts + d, x(-Tt + c)) → 0` uniformly in `t` as `s → ∞`, where
`T > 0` and `x` is continuous and `T`-periodic. For every `b > 0` there is `ε > 0` such that, for
`0 < η ≤ ε`: if `|z - z₀| < η`, `f` is continuous on the closed disk minus `z`, the values of `f` and `f₀` at
equal cylindrical coordinates around `z` and `z₀` are `η`-close when `e^{-2πs} < 2η`, and their values at
equal points at distance at least `η` from `z` and `z₀` are `η`-close, then the values at equal
cylindrical coordinates are `b`-close whenever `e^{-2πs} ≤ r/2`. -/
theorem exists_dist_cylEndAt_le_of_close {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (hT : 0 < T) (d c : ℝ) (x : ℝ → E) (hx : Continuous x) (hxT : Function.Periodic x T) (z₀ : ℂ)
    (r : ℝ) (hr : 0 < r) (f₀ : ℂ → ℝ × E) (hf₀ : ContinuousOn f₀ (closedBall z₀ r \ {z₀}))
    (hlim : ∀ ε > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      dist (f₀ (cylEndAt z₀ s t)) (-T * s + d, x (-T * t + c)) ≤ ε) :
    ∀ b > 0, ∃ ε > 0, ∀ η : ℝ, 0 < η → η ≤ ε → ∀ (z : ℂ) (f : ℂ → ℝ × E), dist z z₀ < η →
      ContinuousOn f (closedBall z₀ r \ {z}) →
      (∀ s t : ℝ, Real.exp (-(2 * π * s)) < 2 * η →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) < η) →
      (∀ w ∈ closedBall z₀ r, η ≤ dist w z → η ≤ dist w z₀ → dist (f w) (f₀ w) < η) →
      ∀ s t : ℝ, Real.exp (-(2 * π * s)) ≤ r / 2 →
        dist (f (cylEndAt z s t)) (f₀ (cylEndAt z₀ s t)) ≤ b := by
  sorry

end FiniteEnergyPlane
