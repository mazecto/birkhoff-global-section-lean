import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit of Conley–Zehnder index at least `3` and `y` a Reeb trajectory.
Let `U` and `W` be `C^l` families (`l ≥ 1`) along `y` on `(a, s) × ℂ` and `(c, d) × ℂ`, and let `m` lie
in both `(a, s)` and `(c, d)`. Then there is a `C^l` family along `y` on `(a, d) × ℂ` that equals `U`
on `(a, m] × ℂ`. -/
theorem exists_isPageFamilyOn_Ioo_glue (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (a s c d m : ℝ) (U W : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l (Set.Ioo a s) U)
    (hW : IsPageFamilyOn H J P γ y l (Set.Ioo c d) W)
    (hm : m ∈ Set.Ioo a s) (hm' : m ∈ Set.Ioo c d) :
    ∃ U' : ℝ × ℂ → V 1, IsPageFamilyOn H J P γ y l (Set.Ioo a d) U' ∧
      ∀ t ∈ Set.Ioc a m, ∀ z, U' (t, z) = U (t, z) := by
  sorry

end FiniteEnergyPlane
