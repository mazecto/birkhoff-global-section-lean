import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Monotonicity at a flat totally real boundary. Let `F` be a finite-dimensional real inner product
space, `J` a smooth almost complex structure on an open set `O ⊆ F`, `L ⊆ F` a linear subspace and
`J₀` a linear map with `J y = J₀` for every `y ∈ O ∩ L` and `⟪J₀ a, b⟫ = 0` for all `a, b ∈ L`. Let
`Q ⊆ O ∩ L` be compact. There are `r₀ > 0` and `c > 0` with the following property. Let `x ∈ Q`,
`0 < r ≤ r₀`, and let `U ⊆ ℂ` be open, not containing the whole closed unit disk `D`. Let `u` be smooth
on `U ∩ D`, `J`-holomorphic on `U ∩ D°`, with `u(U ∩ ∂D) ⊆ L`, mapping `U ∩ D` properly into the ball
`B_r(x)`, and with `x` in its image. Then the Dirichlet energy `∫_{U ∩ D°} ‖Du‖²` is at least `c r²`. -/
theorem energy_ge_of_mapsTo_ball_of_boundary_mem_submodule {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (O : Set F)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ F) (J₀ : F →L[ℝ] F)
    (hJL : ∀ y ∈ O, y ∈ L → J y = J₀) (hJ₀L : ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0)
    (Q : Set F) (hQ : IsCompact Q) (hQO : Q ⊆ O) (hQL : ∀ y ∈ Q, y ∈ L) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Q, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → F,
        ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn J (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ L) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ K : Set F, IsCompact K → K ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' K)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
