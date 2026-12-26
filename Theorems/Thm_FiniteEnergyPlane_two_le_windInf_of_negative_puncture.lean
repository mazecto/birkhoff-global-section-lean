import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 4.13. Let `u` be a finite-energy `J̃`-holomorphic curve on
`ℂ \ Γ` (`Γ` finite) in the symplectization of `S ⊂ ℝ⁴` with positive `dλ`-energy, and let
`z₀ ∈ Γ` be a negative puncture, nondegenerate in the sense of Definition 2.9, whose asymptotic
limit `Q` is a nondegenerate orbit of Conley–Zehnder index at least `3`. Then `wind_∞(u, z₀) ≥ 2`
in the global frame. -/
theorem two_le_windInf_of_negative_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J (↑Γ)ᶜ u) (z₀ : ℂ) (hz₀ : z₀ ∈ Γ)
    (Q : ReebOrbit H) (hend : IsNondegenerateEnd H u (cylEndAt z₀) Q (-1))
    (hQ : Q.IsNondegenerate) (hcz : Q.IsCZAtLeast 3) (hpos : dlambdaEnergy H (↑Γ)ᶜ u ≠ 0) :
    ∃ k : ℤ, HasWindInfAt H u (cylEndAt z₀) (-1) k ∧ 2 ≤ k := by
  sorry

end FiniteEnergyPlane
