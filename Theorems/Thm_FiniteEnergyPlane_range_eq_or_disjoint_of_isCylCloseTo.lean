import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Fast planes close to an embedded fast plane have equal or disjoint images in the
symplectization. Let `u` be an embedded fast finite-energy plane asymptotic to `P` at `∞`, where the
Conley–Zehnder index of `P` is at least `3`. Then there is `ε > 0` such that any two fast
finite-energy planes asymptotic to `P` at `∞` that are `ε`-close to `u` in the sense of
`IsCylCloseTo` have equal or disjoint images in `V 1`. -/
theorem range_eq_or_disjoint_of_isCylCloseTo (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∃ ε > 0, ∀ f₁ f₂ : ℂ → V 1,
      IsFastPlane H J f₁ → IsNondegenerateEnd H f₁ cylInf P 1 → IsCylCloseTo H ε f₁ u →
      IsFastPlane H J f₂ → IsNondegenerateEnd H f₂ cylInf P 1 → IsCylCloseTo H ε f₂ u →
      Set.range f₁ = Set.range f₂ ∨ Disjoint (Set.range f₁) (Set.range f₂) := by
  sorry

end FiniteEnergyPlane
