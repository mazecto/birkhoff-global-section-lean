import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 6.25. Let `u` and `v` be embedded fast finite-energy planes
asymptotic to the same orbit `P` at `∞`, where the Conley–Zehnder index of `P` is at least `3`. If
`proj H ∘ u` and `proj H ∘ v` have the same image, then `u` and `v` differ by an affine
reparametrization and a translation in the symplectization: `u(Az + B) = (c · v)(z)` for all `z`,
for some `c ∈ ℝ` and `A, B ∈ ℂ` with `A ≠ 0`. -/
theorem exists_shiftA_comp_affine_of_range_eq (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u v : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u)
    (hv : IsFastPlane H J v) (hvP : IsNondegenerateEnd H v cylInf P 1) (hve : IsEmbeddedPlane v)
    (hrange : Set.range (proj H ∘ u) = Set.range (proj H ∘ v)) :
    ∃ (c : ℝ) (A B : ℂ), A ≠ 0 ∧ ∀ z, u (A * z + B) = shiftA c v z := by
  sorry

end FiniteEnergyPlane
