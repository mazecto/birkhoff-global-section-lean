import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O` of a finite-dimensional real
vector space `E`, and `L ⊆ E` a linear subspace. Let `u` be `C¹` on the half-disk
`D⁺ = {|z| < 1, Im z ≥ 0}`, `J`-holomorphic in `{|z| < 1, Im z > 0}`, with values in `O`, with
`u(z) ∈ L` for real `z`, and with `E = L ⊕ J(u(z)) L` at every real `z ∈ D⁺`. Then `u` is `C²` on
`D⁺`, up to the real axis. -/
theorem contDiffOn_two_halfDisk_of_isJHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) :
    ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
