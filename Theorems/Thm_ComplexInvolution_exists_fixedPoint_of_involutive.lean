import Mathlib

set_option autoImplicit false

namespace ComplexInvolution

open Complex

/-- A continuous involution of the plane has a fixed point. -/
theorem exists_fixedPoint_of_involutive (h : ℂ → ℂ) (hc : Continuous h) (hi : ∀ z, h (h z) = z) : ∃ z, h z = z := by
  sorry

end ComplexInvolution
