import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform interior `L^p` bounds on second derivatives (Wendl, Lecture 2, Theorem 2.22 (2a) with
`k = 1`, the `W^{2,p}_loc` part): let `p > 2` and let `J_ν → J` in `C^∞_loc` be smooth almost
complex structures on an open set `O ⊆ E`. Let `u_ν` be smooth `J_ν`-holomorphic maps on an open set
`U ⊆ ℂ` with values in a fixed compact `K₀ ⊆ O`, such that on every compact `K ⊆ U` the norms
`‖Du_ν‖_{L^p(K)}` are bounded uniformly in `ν`. Then on every compact `K ⊆ U` the norms
`‖D²u_ν‖_{L^p(K)}` are bounded uniformly in `ν`. -/
theorem exists_eLpNorm_fderiv_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O)
    (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (hmaps : ∀ ν, Set.MapsTo (u ν) U K₀)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ ν,
      eLpNorm (fderiv ℝ (u ν)) (ENNReal.ofReal p) (volume.restrict K) ≤ C) :
    ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ ν,
      eLpNorm (fderiv ℝ (fderiv ℝ (u ν))) (ENNReal.ofReal p) (volume.restrict K) ≤ C := by
  sorry

end JHolomorphic
