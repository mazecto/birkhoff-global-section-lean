import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic half-disks gives `C¹` bounds up to the boundary. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with `u_ν(z) ∈ L` for
real `z`. If `u_ν → v` locally uniformly on `D⁺`, where `v` is continuous with values in `O`, then for every
`r < 1` the derivatives of `u_ν` within `D⁺` are bounded on `{|z| ≤ r, Im z ≥ 0}` uniformly for all large
`ν`. No energy bound is assumed. -/
theorem exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ∀ r < 1, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ D, ‖z‖ ≤ r → ‖fderivWithin ℝ (u ν) D z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
