import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Filter
open scoped ContDiff

/-- Hofer (1993), Theorem 24, in local form, for maps already smooth up to the boundary. Let `J_ν → J` in
`C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional real vector space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with values in a
fixed compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, with uniformly bounded first derivative, and `C^∞`
on `D⁺` for every `ν ≥ N₀`. Then there is `N` such that on each `D⁺ ∩ {|z| ≤ r}` with `r < 1` every
derivative of `u_ν` within `D⁺` is bounded uniformly in `ν ≥ N`. -/
theorem exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (N₀ : ℕ) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D) →
    ∃ N : ℕ, ∀ r < 1, ∀ m : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
      ‖iteratedFDerivWithin ℝ m (u ν) D z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
