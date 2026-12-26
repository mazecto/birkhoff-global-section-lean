import Mathlib

namespace FiniteEnergyPlane

/-- A real sequence on `ℕ` that is bounded below and satisfies `a k + a (k + 2) ≤ 2 a (k + 1)` for
all `k` is monotone. -/
theorem monotone_of_add_le_two_mul_of_bddBelow (a : ℕ → ℝ) (m : ℝ) (hm : ∀ k, m ≤ a k)
    (hc : ∀ k, a k + a (k + 2) ≤ 2 * a (k + 1)) : Monotone a := by
  sorry

end FiniteEnergyPlane
