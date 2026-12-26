import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

/-- Gap between periods. Let `H` be a strictly star-shaped level on which every periodic Reeb orbit
of period at most `C` is nondegenerate. Then there is `γ > 0` such that any two periodic Reeb orbits
of period at most `C` either have the same period or periods differing by at least `γ`. -/
theorem exists_pos_le_abs_sub_period {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) :
    ∃ γ > 0, ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → γ ≤ |Q.T - Q'.T| := by
  sorry

end FiniteEnergyPlane
