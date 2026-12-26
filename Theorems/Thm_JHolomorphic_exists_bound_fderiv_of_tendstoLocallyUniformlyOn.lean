import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps gives locally uniform `C¹` bounds. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then on every compact `K ⊆ U` the
derivatives `Du_ν` are bounded uniformly for all large `ν`. -/
theorem exists_bound_fderiv_of_tendstoLocallyUniformlyOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O : Set E) (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U) (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν))
    (v : ℂ → E) (hv : ContinuousOn v U) (hvO : MapsTo v U O)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ K, ‖fderiv ℝ (u ν) z‖ ≤ M := by
  sorry

end JHolomorphic
