import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Distance to the orbit along an end with an asymptotic eigenvector. Let `u` have an asymptotic
eigenvalue `μ` and eigenvector `v` of `A_P` along the end `e`, with sign `ε` (Hryniewicz,
Theorem 2.11). Then for large `s` the distance from `w(s, t) = proj (u (e s t))` to the image of `P`
is at most `C e^{εμs}`, uniformly in `t`. -/
theorem infDist_endW_le_of_hasAsymptoticEigenvector {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (u : ℂ → V n)
    (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε μ : ℝ) (v : ℝ → V n)
    (hv : HasAsymptoticEigenvector H J u e P ε μ v) :
    ∃ C s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      infDist (endW H u e (s, t)) (Set.range P.x) ≤ C * Real.exp (ε * μ * s) := by
  sorry

end FiniteEnergyPlane
