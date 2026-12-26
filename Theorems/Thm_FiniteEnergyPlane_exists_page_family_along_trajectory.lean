import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.8. Let `P` be a periodic Reeb orbit of Conley–Zehnder index
at least `3` such that `Λ(K, P)` is sequentially compact in `C^∞_loc` for every compact
`K ⊂ V 1 \ {0}` disjoint from the cone `ℝ × x(ℝ)`. If `y` is a Reeb trajectory and
`v ∈ Λ({y 0}, P)`, then for all `l ≥ 1` and `τ > 0` there are `δ > 0` and a `C^l` family `U` along
`y` on `(-δ, τ) × ℂ` with `U(0, ·) = v`. -/
theorem exists_page_family_along_trajectory (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (v : ℂ → V 1)
    (hv : v ∈ embeddedFastPlaneSet H J P {y 0} γ) (l : ℕ) (hl : 1 ≤ l) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ > 0, ∃ U : ℝ × ℂ → V 1, IsPageFamilyOn H J P γ y l (Set.Ioo (-δ) τ) U ∧
      ∀ z, U (0, z) = v z := by
  sorry

end FiniteEnergyPlane
