import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The standard symplectic form `ω₀` on `V n = ℝ^{2n+2}` is antisymmetric. -/
theorem omega0_antisymm {n : ℕ} (u v : V n) : omega0 u v = -omega0 v u := by
  sorry

end FiniteEnergyPlane
