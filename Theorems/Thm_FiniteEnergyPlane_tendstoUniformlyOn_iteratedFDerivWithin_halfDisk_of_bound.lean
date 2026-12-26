import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Pointwise convergence of pseudoholomorphic half-disks with bounded first derivatives is `C^∞_loc`
convergence. Let `J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a
finite-dimensional space `E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`.
Put `D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with values in a
fixed compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with uniformly bounded first derivative. If
`u_ν → v` pointwise on `D⁺`, then `v` is `C^∞` on `D⁺` and every derivative of `u_ν` within `D⁺`
converges to that of `v`, uniformly on compact subsets of `D⁺`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ z ∈ D, Tendsto (fun ν => u ν z) atTop (𝓝 (v z))) →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun ν => iteratedFDerivWithin ℝ m (u ν) D) (iteratedFDerivWithin ℝ m v D) atTop K := by
  sorry

end FiniteEnergyPlane
