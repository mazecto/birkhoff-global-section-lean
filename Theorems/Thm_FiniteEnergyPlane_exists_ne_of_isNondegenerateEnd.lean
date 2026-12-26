import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- A map with a nondegenerate end (Hryniewicz, Definition 2.9) of nonzero sign `ε` is
nonconstant. -/
theorem exists_ne_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ) (u : ℂ → V n)
    (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) {ε : ℝ} (hε : ε ≠ 0)
    (hnd : IsNondegenerateEnd H u e P ε) : ∃ z₁ z₂, u z₁ ≠ u z₂ := by
  sorry

end FiniteEnergyPlane
