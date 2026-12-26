import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps is locally uniform `C¹` convergence. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then `v` is smooth and `J`-holomorphic on
`U`, and `Du_ν → Dv` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O)
    (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ)
    (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (v : ℂ → E) (hv : ContinuousOn v U)
    (hvO : MapsTo v U O) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ ∞ v U ∧ IsJHolomorphicOn J U v ∧
      TendstoLocallyUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop U := by
  sorry

end JHolomorphic
