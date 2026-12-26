import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Monotonicity at the boundary surface `e(K)`. There are `r₀ > 0` and `c > 0`, depending only on
`H`, `J`, `e` and `K`, with the following property. Let `x ∈ e(K)`, `0 < r ≤ r₀`, and let `U ⊆ ℂ` be
open, not containing the whole closed unit disk. Let `u` be smooth on `U ∩ D` (`D` the closed unit disk), `J̃`-holomorphic on `U ∩ D°`, with
`u(U ∩ ∂D) ⊆ e(K)`, mapping `U ∩ D` properly into the ball `B_r(x)`, and with `x` in its image.
Then the Dirichlet energy `∫_{U ∩ D°} ‖Du‖²` is at least `c r²`. -/
theorem energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ e '' K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → V 1, ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn (Jtilde H J) (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ e '' K) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ L : Set (V 1), IsCompact L → L ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' L)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
