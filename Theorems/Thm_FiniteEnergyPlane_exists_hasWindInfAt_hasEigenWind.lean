import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `z₀` be a puncture of sign `ε` of a finite-energy `J̃`-holomorphic curve `u`, nondegenerate
in the sense of Definition 2.9 with asymptotic limit `P`, near which `π du` does not vanish
identically. Then `wind_∞` of `u` at `z₀` is the winding number of an eigenvalue `μ` of `A_P` with
`εμ < 0`. In particular `wind_∞ ≤ α⁻(P)` at a positive puncture and `wind_∞ ≥ α⁺(P)` at a negative one. -/
theorem exists_hasWindInfAt_hasEigenWind (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P ε)
    (hne : ∀ ρ > 0, ∃ z ∈ ball z₀ ρ \ {z₀}, dlambdaDensity H u z ≠ 0) :
    ∃ (k : ℤ) (μ : ℝ), ε * μ < 0 ∧ HasEigenWind J P μ k ∧ HasWindInfAt H u (cylEndAt z₀) ε k ∧
      (ε = 1 → ∀ a : ℤ, IsAlphaMinus J P a → k ≤ a) ∧
      (ε = -1 → ∀ b : ℤ, IsAlphaPlus J P b → b ≤ k) := by
  sorry

end FiniteEnergyPlane
