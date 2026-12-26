import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit of Conley–Zehnder index at least `3` such that `Λ(K, P)` is
sequentially compact in `C^∞_loc` for every compact `K ⊂ V 1 \ {0}` disjoint from the cone
`ℝ × x(ℝ)`. If `y` is a Reeb trajectory and `Λ({y 0}, P)` is not empty, then `Λ({y t}, P)` is not
empty for every `t ≥ 0`. -/
theorem embeddedFastPlaneSet_nonempty_of_isReebTrajectory (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (h0 : (embeddedFastPlaneSet H J P {y 0} γ).Nonempty) (t : ℝ) (ht : 0 ≤ t) :
    (embeddedFastPlaneSet H J P {y t} γ).Nonempty := by
  sorry

end FiniteEnergyPlane
