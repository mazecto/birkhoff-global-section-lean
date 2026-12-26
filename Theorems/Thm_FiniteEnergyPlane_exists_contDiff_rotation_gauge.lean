import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.4. Let `P` be a periodic Reeb orbit of Conley–Zehnder
index at least `3` and `y` a Reeb trajectory. Let `U` and `W` be `C^l` families (`l ≥ 1`) along `y`
on `I × ℂ` and `I' × ℂ`, for open intervals `I`, `I'`. Then there is a function `θ`, of class `C^l`
on `I ∩ I'`, with `U(t, z) = W(t, e^{2π i θ(t)} z)` for all `t ∈ I ∩ I'` and all `z`. -/
theorem exists_contDiff_rotation_gauge (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I I' : Set ℝ) (hI : IsOpen I) (hI' : IsOpen I')
    (hIc : Convex ℝ I) (hIc' : Convex ℝ I') (U W : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (hW : IsPageFamilyOn H J P γ y l I' W) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ l θ (I ∩ I') ∧ ∀ t ∈ I ∩ I', ∀ z,
      U (t, z) = W (t, Complex.exp (((2 * π * θ t : ℝ) : ℂ) * Complex.I) * z) := by
  sorry

end FiniteEnergyPlane
