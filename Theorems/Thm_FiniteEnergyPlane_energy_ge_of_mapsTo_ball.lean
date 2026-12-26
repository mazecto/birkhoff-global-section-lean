import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Monotonicity lemma: Zinger, *Notes on J-holomorphic maps*, Proposition 3.12 (local form);
Gromov 1985; quoted in Wendl, p. 152. Let `J` be a smooth almost complex structure on an open set
`O ⊆ E` and `K ⊆ O` compact. There are `r₀ > 0` and `c > 0` such that for every `p ∈ K` and
`0 < r ≤ r₀`, every smooth `J`-holomorphic map `u` on an open set `U ⊆ ℂ` that maps `U` properly
into the ball `B_r(p)` and passes through `p` has Dirichlet energy `∫_U ‖Du‖² ≥ c r²`.
(Zinger: a compact Riemann surface with boundary whose boundary image avoids a metric ball
`B_ρ(x)` of a `J`-compatible metric `g`, energy `E_g`, and the explicit bound
`ord_x u · ρ² / (1 + C(x) ρ)⁴`. Here: an open `U ⊆ ℂ` with a proper map into a norm ball of `E`,
the operator-norm Dirichlet energy, and an unspecified constant `c`.) -/
theorem energy_ge_of_mapsTo_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ∀ u : ℂ → E, ContDiffOn ℝ ∞ u U →
        JHolomorphic.IsJHolomorphicOn J U u → Set.MapsTo u U (ball p r) →
        (∀ L : Set E, IsCompact L → L ⊆ ball p r → IsCompact (U ∩ u ⁻¹' L)) → p ∈ u '' U →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
