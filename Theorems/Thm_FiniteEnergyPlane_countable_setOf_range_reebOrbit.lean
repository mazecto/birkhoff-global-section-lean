import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- If every periodic Reeb orbit on a strictly star-shaped level is nondegenerate, then there are at most countably many
images of periodic Reeb orbits. -/
theorem countable_setOf_range_reebOrbit {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) :
    {A : Set (V n) | ∃ Q : ReebOrbit H, Set.range Q.x = A}.Countable := by
  sorry

end FiniteEnergyPlane
