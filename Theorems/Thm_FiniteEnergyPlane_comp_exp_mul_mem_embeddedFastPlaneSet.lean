import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The set `Λ(K, P)` is invariant under rotations of the domain: if `u ∈ Λ(K, P)`, then
`z ↦ u (e^{2πiα} z)` lies in `Λ(K, P)` for every real `α`. -/
theorem comp_exp_mul_mem_embeddedFastPlaneSet (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (K : Set (V 1)) (γ : ℝ) (u : ℂ → V 1) (hu : u ∈ embeddedFastPlaneSet H J P K γ) (α : ℝ) :
    (fun z => u (Complex.exp (((2 * π * α : ℝ) : ℂ) * Complex.I) * z)) ∈
      embeddedFastPlaneSet H J P K γ := by
  sorry

end FiniteEnergyPlane
