import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Before the first return to the initial leaf a family of planes is injective in `S`. -/
theorem injOn_pageMap_Ioo (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (L : ℝ) (hLI : Set.Icc 0 L ⊆ I)
    (hyL : y L ∈ Set.range (fun z => pageMap H U (0, z)))
    (hmin : ∀ t ∈ Set.Ioo 0 L, y t ∉ Set.range (fun z => pageMap H U (0, z))) :
    Set.InjOn (pageMap H U) (Set.Ioo 0 L ×ˢ Set.univ) := by
  sorry

end FiniteEnergyPlane
