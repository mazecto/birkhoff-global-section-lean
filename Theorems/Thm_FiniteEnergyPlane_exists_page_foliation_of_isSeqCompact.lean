import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit of Conley–Zehnder index at least `3` and `0 < γ < P.T`, and suppose that
`Λ(K, P)` is sequentially compact in `C^∞_loc` for every compact `K ⊂ V 1 \ {0}` disjoint from the
cone `ℝ × x(ℝ)`; no nondegeneracy is assumed. Let `y` be a Reeb trajectory and `v ∈ Λ({y 0}, P)` such that
`y τ` lies in the image of `proj H ∘ v` for some `τ > 0`. Then for every `l ≥ 1` there are `L, δ > 0` and a `C^l`
family `U` with `U(0, ·) = v` satisfying `IsPageFoliation`. -/
theorem exists_page_foliation_of_isSeqCompact (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (v : ℂ → V 1)
    (hv : v ∈ embeddedFastPlaneSet H J P {y 0} γ) (τ : ℝ) (hτ : 0 < τ)
    (hret : y τ ∈ Set.range (fun z => proj H (v z))) (l : ℕ) (hl : 1 ≤ l) :
    ∃ L > 0, ∃ δ > 0, ∃ U : ℝ × ℂ → V 1, IsPageFoliation H J P γ y l L δ U ∧
      ∀ z, U (0, z) = v z := by
  sorry

end FiniteEnergyPlane
