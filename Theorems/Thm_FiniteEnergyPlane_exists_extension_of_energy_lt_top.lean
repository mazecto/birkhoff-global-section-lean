import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Removal of singularities: Zinger, *Notes on J-holomorphic maps*, Proposition 5.1; Wendl,
Theorem 9.2 (p. 152). Let `J` be a smooth almost complex structure on an open set `O ⊆ E` and
`K ⊆ O` compact. A smooth `J`-holomorphic map on the punctured unit disc with values in `K` and
finite Dirichlet energy `∫ ‖Du‖²` extends to a smooth `J`-holomorphic map on the disc with values
in `K`. (Zinger assumes the target manifold compact; here the image lies in a compact `K ⊆ O`.) -/
theorem exists_extension_of_energy_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (u : ℂ → E) (hu : ContDiffOn ℝ ∞ u (ball 0 1 \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ {0}) u)
    (hmaps : Set.MapsTo u (ball 0 1 \ {0}) K)
    (hE : ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤) :
    ∃ v : ℂ → E, ContDiffOn ℝ ∞ v (ball 0 1) ∧ JHolomorphic.IsJHolomorphicOn J (ball 0 1) v ∧
      Set.MapsTo v (ball 0 1) K ∧ ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → v z = u z := by
  sorry

end FiniteEnergyPlane
