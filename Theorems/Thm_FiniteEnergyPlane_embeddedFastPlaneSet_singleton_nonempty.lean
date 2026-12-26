import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- A normalised embedded fast plane through every point off the asymptotic orbit. Let `P` be a periodic Reeb orbit such that every periodic
orbit of period at most `P.T` is nondegenerate with Conley–Zehnder index at least `3`, and suppose that there is an embedded fast
finite-energy plane asymptotic to `P`. Then for `0 < γ < P.T` and every point `p` of the level off the image of `P` the set
`Λ({p}, P)` with normalisation `γ` is nonempty. -/
theorem embeddedFastPlaneSet_singleton_nonempty (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T) (p : V 1) (hp : p ∈ energySurface H) (hpP : p ∉ Set.range P.x) :
    (embeddedFastPlaneSet H J P {p} γ).Nonempty := by
  sorry

end FiniteEnergyPlane
