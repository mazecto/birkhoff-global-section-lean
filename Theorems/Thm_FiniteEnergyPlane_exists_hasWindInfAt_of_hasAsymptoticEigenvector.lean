import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Lemma 2.16 and Remark 2.17; Hryniewicz (Trans. AMS 2012), Lemma 6.8: at a puncture
`z₀` of sign `ε` where `u` has an asymptotic eigenvector `v` (Theorem 2.11), the asymptotic
winding `wind_∞` of `u` at `z₀` is defined and equals the winding number of `v` in the global
frame. -/
theorem exists_hasWindInfAt_of_hasAsymptoticEigenvector (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u (cylEndAt z₀) P ε μ v) :
    ∃ k : ℤ, HasXiLoopWind P v k ∧ HasWindInfAt H u (cylEndAt z₀) ε k := by
  sorry

end FiniteEnergyPlane
