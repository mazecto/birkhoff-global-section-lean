import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The standard symplectic form on `V n = ℝ^{2n+2}` with the sup norm is bounded:
`|ω₀(u, v)| ≤ (2n + 2) ‖u‖ ‖v‖`. -/
theorem abs_omega0_le {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ := by
  sorry

end FiniteEnergyPlane
