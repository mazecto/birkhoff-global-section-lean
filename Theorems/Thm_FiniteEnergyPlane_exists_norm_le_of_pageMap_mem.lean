import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A compact subset of the complement of `x(ℝ)` meets the leaves of a family only at bounded parameters, uniformly on compact time intervals. -/
theorem exists_norm_le_of_pageMap_mem (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (a b : ℝ) (hab : Set.Icc a b ⊆ I)
    (K : Set (V 1)) (hK : IsCompact K) (hKP : Disjoint K (Set.range P.x)) :
    ∃ r : ℝ, ∀ t ∈ Set.Icc a b, ∀ z, pageMap H U (t, z) ∈ K → ‖z‖ ≤ r := by
  sorry

end FiniteEnergyPlane
