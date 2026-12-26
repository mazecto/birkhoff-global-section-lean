import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- There is an admissible function in Hofer's energy (smooth, nondecreasing, with values in
`[0, 1]`) whose derivative is bounded below by a positive constant on `(-1, 1)`. -/
theorem exists_admissible_le_deriv :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t := by
  sorry

end FiniteEnergyPlane
