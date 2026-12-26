import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

/-- Let `a < b` and let `f : ℝ → ℝ` have derivative `f' t` at every `t ∈ [a, b]`. If `f a = 0`
and `f' t > 0` at every zero `t ∈ [a, b]` of `f`, then `f b > 0`. -/
theorem pos_of_hasDerivAt_pos_of_eq_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (ha : f a = 0)
    (hz : ∀ t ∈ Set.Icc a b, f t = 0 → 0 < f' t) : 0 < f b := by
  sorry

end FiniteEnergyPlane
