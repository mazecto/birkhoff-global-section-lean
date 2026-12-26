import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit of Conley–Zehnder index at least `3` on a strictly star-shaped level in
`ℝ⁴`, possibly degenerate, let `0 < γ < P.T`, and suppose that `Λ(K, P)` is sequentially compact in `C^∞_loc` for every
compact `K ⊂ V 1 \ {0}` disjoint from the cone `ℝ × x(ℝ)`. If there is an embedded fast finite-energy plane asymptotic
to `P` at `∞`, then for every `l ≥ 1` there is a `C^l` open book decomposition of the level with binding `P` whose
pages are projections of such planes (`IsPlaneOpenBook`). -/
theorem exists_planeOpenBook_of_isSeqCompact (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀) (l : ℕ) (hl : 1 ≤ l) :
    ∃ U : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l U := by
  sorry

end FiniteEnergyPlane
