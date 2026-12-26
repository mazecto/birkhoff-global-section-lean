import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Decay of the weighted gradient at a puncture (Wendl, Theorem 9.2). Let `J` be a smooth almost
complex structure on an open set `O ⊆ E` and `K ⊆ O` compact. For a smooth `J`-holomorphic map on
the punctured unit disc with values in `K`, finite Dirichlet energy `∫ ‖Du‖²` and `|z| ‖Du(z)‖`
bounded near the puncture, `|z| ‖Du(z)‖ → 0` as `z → 0`. -/
theorem tendsto_norm_mul_fderiv_of_energy_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (u : ℂ → E) (hu : ContDiffOn ℝ ∞ u (ball 0 1 \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 \ {0}) u)
    (hmaps : Set.MapsTo u (ball 0 1 \ {0}) K)
    (hE : ∫⁻ z in ball 0 1 \ {0}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    Tendsto (fun z : ℂ => ‖z‖ * ‖fderiv ℝ u z‖) (𝓝[≠] 0) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
