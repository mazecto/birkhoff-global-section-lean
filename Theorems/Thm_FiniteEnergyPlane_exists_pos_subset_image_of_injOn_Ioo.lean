import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Field.Basic

namespace FiniteEnergyPlane

/-- A real function that is continuous and injective on `(-a, a)` takes every value close enough to `f 0`
somewhere in `(-a, a)`. -/
theorem exists_pos_subset_image_of_injOn_Ioo (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Ioo (-a) a)) (hi : Set.InjOn f (Set.Ioo (-a) a)) :
    ∃ η > 0, ∀ y : ℝ, |y - f 0| < η → ∃ τ ∈ Set.Ioo (-a) a, f τ = y := by
  sorry

end FiniteEnergyPlane
