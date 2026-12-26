import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- If `H : [0, 1] × [0, 1] → S¹ ⊆ ℂ` is continuous and `H (s, 0)`, `H (s, 1)` do not depend on
`s`, then continuous arguments of `t ↦ H (0, t)` and of `t ↦ H (1, t)` have the same
increment `θ(1) - θ(0)`. -/
theorem argLift_increment_eq_of_homotopy
    (H : C(unitInterval × unitInterval, ℂ)) (hH : ∀ p, ‖H p‖ = 1)
    (h0 : ∀ s, H (s, 0) = H (0, 0)) (h1 : ∀ s, H (s, 1) = H (0, 1))
    (θ θ' : unitInterval → ℝ) (hθ : IsArgLift (fun t => H (0, t)) θ)
    (hθ' : IsArgLift (fun t => H (1, t)) θ') :
    θ 1 - θ 0 = θ' 1 - θ' 0 := by sorry

end ConleyZehnder
