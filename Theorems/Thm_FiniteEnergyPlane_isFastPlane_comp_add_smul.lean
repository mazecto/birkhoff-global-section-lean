import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Embedded fast finite-energy planes asymptotic to `P` at `∞` stay so under real affine changes of
the domain: if `u` is one, then so is `z ↦ u (ζ + ρ z)` for every `ζ ∈ ℂ` and `ρ > 0`. -/
theorem isFastPlane_comp_add_smul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) (ζ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    IsFastPlane H J (fun z => u (ζ + ρ • z)) ∧
      IsNondegenerateEnd H (fun z => u (ζ + ρ • z)) cylInf P 1 ∧
      IsEmbeddedPlane (fun z => u (ζ + ρ • z)) := by
  sorry

end FiniteEnergyPlane
