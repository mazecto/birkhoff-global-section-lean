import Definitions.Def_FiniteEnergyPlane_Setting

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be an even function on `ℝ^{2n+2}`. Under `y ↦ -y`, the radial scaling factor `scaleToS H` and the symplectization coordinate `aCoord H` are invariant and the radial projection `proj H` is odd. The forms `dH`, `λ₀` and `ω₀` are invariant, the Reeb field is odd, and `-v ∈ ξ_{-x}` if and only if `v ∈ ξ_x`. -/
theorem even_level_symmetry {n : ℕ} (H : V n → ℝ) (he : ∀ x, H (-x) = H x) :
    (∀ y, scaleToS H (-y) = scaleToS H y) ∧ (∀ y, aCoord H (-y) = aCoord H y) ∧
    (∀ y, proj H (-y) = -proj H y) ∧ (∀ x v, fderiv ℝ H (-x) (-v) = fderiv ℝ H x v) ∧
    (∀ x v : V n, liouville (-x) (-v) = liouville x v) ∧ (∀ u v : V n, omega0 (-u) (-v) = omega0 u v) ∧
    (∀ x, reeb H (-x) = -reeb H x) ∧ (∀ x v, IsInXi H (-x) (-v) ↔ IsInXi H x v) := by
  sorry

end FiniteEnergyPlane
