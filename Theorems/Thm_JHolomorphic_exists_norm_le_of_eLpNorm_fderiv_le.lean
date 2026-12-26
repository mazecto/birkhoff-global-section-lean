import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal

/-- Uniform local sup bounds from uniform local `W^{1,p}` bounds, `p > 2`: let `f_ν` be `C¹`
maps on an open set `U ⊆ ℂ` with values in a complete real normed space. If on every compact
`K ⊆ U` the norms `‖f_ν‖_{L^p(K)}` and `‖Df_ν‖_{L^p(K)}` are bounded uniformly in `ν`, then on
every compact `K ⊆ U` the values `‖f_ν(z)‖` are bounded uniformly in `ν` and `z ∈ K`. -/
theorem exists_norm_le_of_eLpNorm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (p : ℝ) (hp : 2 < p) (U : Set ℂ) (hU : IsOpen U) (f : ℕ → ℂ → F)
    (hf : ∀ ν, ContDiffOn ℝ 1 (f ν) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ ν,
      eLpNorm (f ν) (ENNReal.ofReal p) (volume.restrict K) ≤ C ∧
        eLpNorm (fderiv ℝ (f ν)) (ENNReal.ofReal p) (volume.restrict K) ≤ C) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ ν, ∀ z ∈ K, ‖f ν z‖ ≤ M := by
  sorry

end JHolomorphic
