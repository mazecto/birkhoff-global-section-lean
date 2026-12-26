import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- If `ι` has at least three elements, every loop in `ℝ^ι ∖ {0}` based at `x₀` is homotopic to
the constant loop through loops in `ℝ^ι ∖ {0}` based at `x₀`. -/
theorem nonzeroLoop_homotopic_const_of_three_le_card {ι : Type*} [Fintype ι]
    (hι : 3 ≤ Fintype.card ι) (x₀ : ι → ℝ) (v : C(unitInterval, ι → ℝ)) (hv : ∀ t, v t ≠ 0)
    (h0 : v 0 = x₀) (h1 : v 1 = x₀) :
    ∃ H : C(unitInterval × unitInterval, ι → ℝ), (∀ t, H (0, t) = v t) ∧
      (∀ t, H (1, t) = x₀) ∧ (∀ p, H p ≠ 0) ∧ (∀ s, H (s, 0) = x₀) ∧ ∀ s, H (s, 1) = x₀ := by sorry

end CauchyRiemannIndex
