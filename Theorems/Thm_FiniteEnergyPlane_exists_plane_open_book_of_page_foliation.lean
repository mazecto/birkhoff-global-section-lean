import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 7.2.2, (108). Let `P` be a periodic Reeb orbit of Conley–Zehnder
index at least `3`, `y` a Reeb trajectory and `U` a `C^l` family (`l ≥ 1`) with `IsPageFoliation`
on an interval of length `L` (with margin `δ`). Then there is a map satisfying `IsPlaneOpenBook`
at the same regularity `l`. -/
theorem exists_plane_open_book_of_page_foliation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (U : ℝ × ℂ → V 1)
    (hU : IsPageFoliation H J P γ y l L δ U) :
    ∃ W : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l W := by
  sorry

end FiniteEnergyPlane
