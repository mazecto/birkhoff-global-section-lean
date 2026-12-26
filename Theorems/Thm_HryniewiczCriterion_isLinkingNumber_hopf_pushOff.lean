import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

/-- The Hopf circle `(cos 2πs, sin 2πs, 0, 0)` in the unit sphere has linking number `-1` with its small
push-offs along `Q₂`, the first vector of the global frame of the standard contact structure. -/
theorem isLinkingNumber_hopf_pushOff :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber
        (fun s => radialNormalize
          ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])
        (fun s => radialNormalize
          (![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] +
            ε • quatQ2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0])) (-1) := by sorry

end HryniewiczCriterion
