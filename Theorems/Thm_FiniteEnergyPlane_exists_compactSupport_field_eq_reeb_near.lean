import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- A compactly supported smooth vector field on `V n` that agrees with the Reeb field near a
strictly star-shaped level `S = H⁻¹(1)`: it is smooth, vanishes outside a compact set, is tangent
to every level of `H` (`dH(X) = 0` everywhere), and on a neighbourhood of each point of `S` it
equals `reeb H` and satisfies `λ₀(X) = 1`. -/
theorem exists_compactSupport_field_eq_reeb_near {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ X : V n → V n, ContDiff ℝ ∞ X ∧ (∃ K : Set (V n), IsCompact K ∧ ∀ y, y ∉ K → X y = 0) ∧
      (∀ y, fderiv ℝ H y (X y) = 0) ∧
      ∀ x ∈ energySurface H, ∀ᶠ z in 𝓝 x, X z = reeb H z ∧ liouville z (X z) = 1 := by
  sorry

end FiniteEnergyPlane
