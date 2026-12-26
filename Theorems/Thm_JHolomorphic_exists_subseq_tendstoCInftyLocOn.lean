import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

/-- Wendl, Proposition 9.1 (p. 151): let `J_ν → J` in `C^∞_loc` be smooth almost complex
structures on an open set `O ⊆ E`. Every sequence of `C¹` maps `u_ν` on the open unit disc that are
`J_ν`-holomorphic, take values in a fixed compact `K₀ ⊆ O` and have uniformly bounded first
derivative has a subsequence converging in `C^∞_loc` on the disc; the limit is a `C^∞`
`J`-holomorphic map with values in `K₀`. -/
theorem exists_subseq_tendstoCInftyLocOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O)
    (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (ball 0 1))
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (ball 0 1) K₀) (C : ℝ)
    (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → E, ContDiffOn ℝ ∞ v (ball 0 1) ∧
      IsJHolomorphicOn J (ball 0 1) v ∧ Set.MapsTo v (ball 0 1) K₀ ∧
      TendstoCInftyLocOn (fun ν => u (φ ν)) v (ball 0 1) := by
  sorry

end JHolomorphic
