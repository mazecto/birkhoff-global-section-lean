import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- A loop in `ℂ ∖ {0}` whose direction `v / |v|` has a continuous argument with equal end
values is homotopic to the constant loop through loops in `ℂ ∖ {0}` with the same base point. -/
theorem complexLoop_homotopic_const_of_argLift (v : C(unitInterval, ℂ)) (hv : ∀ t, v t ≠ 0)
    (h1 : v 1 = v 0) (θ : unitInterval → ℝ)
    (hθ : IsArgLift (fun t => v t / (‖v t‖ : ℂ)) θ) (hθ1 : θ 1 = θ 0) :
    ∃ H : C(unitInterval × unitInterval, ℂ), (∀ t, H (0, t) = v t) ∧ (∀ t, H (1, t) = v 0) ∧
      (∀ p, H p ≠ 0) ∧ (∀ s, H (s, 0) = v 0) ∧ ∀ s, H (s, 1) = v 0 := by sorry

end CauchyRiemannIndex
