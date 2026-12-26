import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Regularity from the `s`-derivative on a half-disk of radius `ρ`. Let `J` be a smooth almost
complex structure on an open set `O` of a finite-dimensional real vector space `E`, `ρ > 0` and
`D⁺_ρ = {|z| < ρ, Im z ≥ 0}`. Let `u` be `C¹` on `D⁺_ρ` with values in `O` and `J`-holomorphic on
`{|z| < ρ, Im z > 0}`. If `u` and `∂ₛu = Du(·) 1` (the derivative within `D⁺_ρ`) are both `C^n` on
`D⁺_ρ`, then `u` is `C^{n+1}` on `D⁺_ρ`. -/
theorem contDiffOn_succ_halfDisk_radius_of_fderivWithin_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (ρ : ℝ) (hρ : 0 < ρ) (u : ℂ → E) (n : ℕ)
    (hu1 : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hun : ContDiffOn ℝ n u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hds : ContDiffOn ℝ n (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} z 1)
      {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im}) :
    ContDiffOn ℝ (n + 1) u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
