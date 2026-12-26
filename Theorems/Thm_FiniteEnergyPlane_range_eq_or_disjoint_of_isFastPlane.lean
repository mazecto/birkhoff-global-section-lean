import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 6.23; Hofer–Wysocki–Zehnder (GAFA 1995), Theorem 4.11.
Let `u` and `v` be embedded fast finite-energy planes asymptotic to the same orbit `P` at `∞`,
whose `S`-components do not meet `x(ℝ)`. Then the images of `proj H ∘ u` and `proj H ∘ v` are
equal or disjoint. -/
theorem range_eq_or_disjoint_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u v : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u)
    (hv : IsFastPlane H J v) (hvP : IsNondegenerateEnd H v cylInf P 1) (hve : IsEmbeddedPlane v)
    (humiss : ∀ z, proj H (u z) ∉ Set.range P.x) (hvmiss : ∀ z, proj H (v z) ∉ Set.range P.x) :
    Set.range (proj H ∘ u) = Set.range (proj H ∘ v) ∨
      Disjoint (Set.range (proj H ∘ u)) (Set.range (proj H ∘ v)) := by
  sorry

end FiniteEnergyPlane
