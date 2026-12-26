import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u ∈ Λ(K, P)`, then for all `c ∈ ℝ` and `A, B ∈ ℂ` with `A ≠ 0` the map
`z ↦ e^{2c} u(A z + B)` is an embedded fast finite-energy plane asymptotic to `P` at `∞`. -/
theorem isFastPlane_exp_smul_comp_affine (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (K : Set (V 1)) (γ : ℝ) (u : ℂ → V 1) (hu : u ∈ embeddedFastPlaneSet H J P K γ)
    (c : ℝ) (A B : ℂ) (hA : A ≠ 0) :
    IsFastPlane H J (fun z => Real.exp (2 * c) • u (A * z + B)) ∧
      IsNondegenerateEnd H (fun z => Real.exp (2 * c) • u (A * z + B)) cylInf P 1 ∧
      IsEmbeddedPlane (fun z => Real.exp (2 * c) • u (A * z + B)) := by
  sorry

end FiniteEnergyPlane
