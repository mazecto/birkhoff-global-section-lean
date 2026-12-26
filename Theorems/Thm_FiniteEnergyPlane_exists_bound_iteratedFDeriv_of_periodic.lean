import Mathlib

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A map `Φ(φ, v)` that is smooth on `ℝ × B(0, r)` and `T`-periodic in `φ` has each derivative
`D^n Φ` bounded on `ℝ × closedBall(0, r/2)`. -/
theorem exists_bound_iteratedFDeriv_of_periodic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ × E → F) (T r : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ ball (0 : E) r))
    (hper : ∀ (φ : ℝ) (v : E), ‖v‖ < r → Φ (φ + T, v) = Φ (φ, v)) (n : ℕ) :
    ∃ C : ℝ, ∀ (φ : ℝ) (v : E), ‖v‖ ≤ r / 2 → ‖iteratedFDeriv ℝ n Φ (φ, v)‖ ≤ C := by
  sorry

end FiniteEnergyPlane
