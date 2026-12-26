import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 6.22. Let `u` be a fast finite-energy plane asymptotic to
`P` at `∞` whose `S`-component `proj H ∘ u` does not meet `x(ℝ)`. Then `proj H ∘ u` is a proper
embedding of `ℂ` into `S \ x(ℝ)`: it is injective, its derivative is injective at every point, and
the preimage of every compact set disjoint from `x(ℝ)` is bounded. -/
theorem isProperEmbedding_proj_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) :
    Function.Injective (proj H ∘ u) ∧
      (∀ z, Function.Injective (fderiv ℝ (proj H ∘ u) z)) ∧
      ∀ K : Set (V 1), IsCompact K → Disjoint K (Set.range P.x) →
        Bornology.IsBounded ((proj H ∘ u) ⁻¹' K) := by
  sorry

end FiniteEnergyPlane
