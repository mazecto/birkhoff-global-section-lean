import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O ⊆ E`, and let `u` be `C¹` on the
half-disk `D⁺ = {|z| < 1, Im z ≥ 0}`, with values in `O`, and `J`-holomorphic on
`{|z| < 1, Im z > 0}`. If, for some `n ∈ ℕ`, both `u` and its derivative within `D⁺` in the real
direction, `z ↦ ∂ₛu(z)`, are `Cⁿ` on `D⁺`, then `u` is `C^{n+1}` on `D⁺`. -/
theorem contDiffOn_succ_halfDisk_of_fderivWithin_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
