import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 7.2.1 (variant). Let `P` be a periodic Reeb orbit of
Conley–Zehnder index at least `3`, `0 < γ < P.T`, and suppose `Λ(K, P)` is sequentially compact in
`C^∞_loc` for every compact `K ⊂ V 1 \ {0}` disjoint from the cone `ℝ × x(ℝ)`. If there is an
embedded fast finite-energy plane asymptotic to `P` at `∞`, then there are a Reeb trajectory `y`, a
plane `v ∈ Λ({y 0}, P)` and `τ > 0` such that `y τ` lies in the image of `proj H ∘ v`. -/
theorem exists_trajectory_return (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀) :
    ∃ y : ℝ → V 1, IsReebTrajectory H y ∧ ∃ v ∈ embeddedFastPlaneSet H J P {y 0} γ,
      ∃ τ > 0, y τ ∈ Set.range (fun z => proj H (v z)) := by
  sorry

end FiniteEnergyPlane
