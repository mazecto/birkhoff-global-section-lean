import Definitions.Def_HryniewiczCriterion_GlobalSection

namespace HryniewiczCriterion

/-- Hryniewicz, p. 3: on the boundary of an ellipsoid, each of the two axis circles is
the binding of an adapted open book decomposition with disk-like pages. -/
theorem ellipsoid_axes_bind_adapted_open_books (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (P : PeriodicOrbit
      (fun x : R4 => (x 0 ^ 2 + x 1 ^ 2) / r₁ ^ 2 + (x 2 ^ 2 + x 3 ^ 2) / r₂ ^ 2))
    (hP : P.IsPrime)
    (haxis : P.image ⊆ {x | x 2 = 0 ∧ x 3 = 0} ∨ P.image ⊆ {x | x 0 = 0 ∧ x 1 = 0}) :
    HasAdaptedDiskOpenBook
      (fun x : R4 => (x 0 ^ 2 + x 1 ^ 2) / r₁ ^ 2 + (x 2 ^ 2 + x 3 ^ 2) / r₂ ^ 2) P := by sorry

end HryniewiczCriterion
