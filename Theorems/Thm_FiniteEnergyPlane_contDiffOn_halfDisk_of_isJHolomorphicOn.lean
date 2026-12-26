import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Hofer (1993), Theorem 22, in local form. Let `J` be a smooth almost complex structure on an open set `O`
of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u` be `C¹` on `D⁺`, `J`-holomorphic in its interior, with values in `O`,
with `u(z) ∈ L` for real `z`, and with `E = L ⊕ J(u(z)) L` at every real `z ∈ D⁺`. Then `u` is `C^∞` on
`D⁺`, up to the real axis. -/
theorem contDiffOn_halfDisk_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    ContDiffOn ℝ 1 u D → JHolomorphic.IsJHolomorphicOn J D₀ u → Set.MapsTo u D O →
    (∀ z ∈ D, z.im = 0 → u z ∈ L) →
    (∀ z ∈ D, z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) →
    ContDiffOn ℝ ∞ u D := by
  sorry

end FiniteEnergyPlane
