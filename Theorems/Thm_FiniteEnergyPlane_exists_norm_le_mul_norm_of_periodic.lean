import Mathlib

namespace FiniteEnergyPlane

open Metric

/-- A `C¹` map `Φ(φ, v)` on `ℝ × B(0, r)`, `T`-periodic in `φ` and vanishing on `v = 0`, is bounded
by a constant times `‖v‖` on `ℝ × B̄(0, r/2)`, uniformly in `φ`. -/
theorem exists_norm_le_mul_norm_of_periodic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ × E → F) (T r : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.univ ×ˢ ball (0 : E) r))
    (hper : ∀ (φ : ℝ) (v : E), ‖v‖ < r → Φ (φ + T, v) = Φ (φ, v))
    (h0 : ∀ φ : ℝ, Φ (φ, 0) = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (φ : ℝ) (v : E), ‖v‖ ≤ r / 2 → ‖Φ (φ, v)‖ ≤ L * ‖v‖ := by
  sorry

end FiniteEnergyPlane
