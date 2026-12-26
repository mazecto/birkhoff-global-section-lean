import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace CauchyRiemannIndex

open MeasureTheory
open scoped ENNReal

/-- If `f ∈ Lᵖ ∩ L^q` with `0 < p ≤ r ≤ q < ∞`, then `f ∈ L^r`. -/
theorem memLp_of_le_of_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} {p q r : ℝ≥0∞} (hp0 : p ≠ 0) (hpr : p ≤ r) (hrq : r ≤ q)
    (hqt : q ≠ ⊤) (hfp : MemLp f p μ) (hfq : MemLp f q μ) : MemLp f r μ := by
  sorry

end CauchyRiemannIndex
