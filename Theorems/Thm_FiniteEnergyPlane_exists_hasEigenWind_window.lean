import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

/-- Let `P` be a periodic Reeb orbit, possibly degenerate, with Conley–Zehnder index at least `3`.
Then there is `δ < 0` which is not an eigenvalue of the asymptotic operator `A_P`, such that every
eigenvalue below `δ` has winding number at most `1` and every eigenvalue above `δ` has winding
number at least `2`, in the global frame of `ξ`. -/
theorem exists_hasEigenWind_window (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (hcz : P.IsCZAtLeast 3) :
    ∃ δ < 0, (∀ v, ¬ IsAsymptoticEigen J P δ v) ∧
      ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k) := by
  sorry

end FiniteEnergyPlane
