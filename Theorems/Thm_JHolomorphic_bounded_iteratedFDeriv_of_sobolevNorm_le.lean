import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

/-- Wendl, Theorem 2.22 (2a) (p. 35), case `k = 1`: let `p > 2` and let `J_ν → J` in `C^∞_loc`
be smooth almost complex structures on an open set `O ⊆ E`. If smooth `J_ν`-holomorphic maps
`u_ν` on the open unit disc, with values in a fixed compact `K₀ ⊆ O`, are uniformly bounded in
`W^{1,p}`, then on every compact subset of the disc every derivative `Dᵐ u_ν` is bounded
uniformly in `ν`. (Wendl takes `E = O = ℂⁿ`, where the `W^{1,p}` bound already confines the
images to a compact set.) -/
theorem bounded_iteratedFDeriv_of_sobolevNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O)
    (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (ball 0 1))
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (ball 0 1) K₀) (C : ℝ≥0)
    (hC : ∀ ν, sobolevNorm 1 (ENNReal.ofReal p) (ball 0 1) (u ν) ≤ C) :
    ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∀ m : ℕ,
      ∃ M : ℝ, ∀ ν, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (u ν) z‖ ≤ M := by
  sorry

end JHolomorphic
