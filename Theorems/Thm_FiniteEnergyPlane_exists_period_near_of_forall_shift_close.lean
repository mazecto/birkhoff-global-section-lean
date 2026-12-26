import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `x : ℝ → E` be continuous and `T`-periodic. For every `δ > 0` there is `η > 0` such that
whenever the shift `x(· + a)` is uniformly `η`-close to `x`, the number `a` lies within `δ` of an
exact period `p` of `x` (`x(y + p) = x(y)` for all `y`). -/
theorem exists_period_near_of_forall_shift_close {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {T : ℝ} (hT : 0 < T) (hx : Continuous x) (hxT : Function.Periodic x T)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ η > 0, ∀ a : ℝ, (∀ y : ℝ, ‖x (y + a) - x y‖ ≤ η) →
      ∃ p : ℝ, (∀ y : ℝ, x (y + p) = x y) ∧ |a - p| < δ := by
  sorry

end FiniteEnergyPlane
