import Mathlib

namespace FiniteEnergyPlane

open Filter Topology Set

/-- Let `x : ℝ → E` and `y : ℝ → F` be continuous and `T`-periodic, and suppose every period of
`x` is a period of `y`. Then shifts of `y` are uniformly close whenever the same shifts of `x` are
uniformly close. -/
theorem shift_close_of_shift_close_of_periodic {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {x : ℝ → E} {y : ℝ → F} {T : ℝ} (hT : 0 < T)
    (hx : Continuous x) (hy : Continuous y) (hxT : Function.Periodic x T)
    (hyT : Function.Periodic y T)
    (hper : ∀ a : ℝ, (∀ τ, x (τ + a) = x τ) → ∀ τ, y (τ + a) = y τ) :
    ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, (∀ τ, ‖x (τ + a) - x (τ + b)‖ ≤ δ) →
      ∀ τ, ‖y (τ + a) - y (τ + b)‖ ≤ ε := by
  sorry

end FiniteEnergyPlane
