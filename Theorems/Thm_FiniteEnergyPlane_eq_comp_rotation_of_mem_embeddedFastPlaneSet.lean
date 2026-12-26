import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.1. Let `P` be a periodic Reeb orbit of Conley–Zehnder index
at least `3` and `y₀ ∈ V 1`. Two planes in `Λ({y₀}, P)` differ by a rotation of the domain: there
is `θ ∈ ℝ` with `u(e^{iθ} z) = v(z)` for every `z`. -/
theorem eq_comp_rotation_of_mem_embeddedFastPlaneSet (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y₀ : V 1) (u v : ℂ → V 1)
    (hu : u ∈ embeddedFastPlaneSet H J P {y₀} γ) (hv : v ∈ embeddedFastPlaneSet H J P {y₀} γ) :
    ∃ θ : ℝ, ∀ z, u (Complex.exp ((θ : ℂ) * Complex.I) * z) = v z := by
  sorry

end FiniteEnergyPlane
