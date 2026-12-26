import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- A continuous `f : [0, 1] → S¹ ⊆ ℂ` has a continuous argument, and all continuous
arguments of `f` have the same increment `θ(1) - θ(0)`. -/
theorem argLift_exists_increment_unique {f : unitInterval → ℂ} (hf : Continuous f)
    (h1 : ∀ t, ‖f t‖ = 1) :
    (∃ θ, IsArgLift f θ) ∧
      ∀ θ θ', IsArgLift f θ → IsArgLift f θ' → θ 1 - θ 0 = θ' 1 - θ' 0 := by sorry

end ConleyZehnder
