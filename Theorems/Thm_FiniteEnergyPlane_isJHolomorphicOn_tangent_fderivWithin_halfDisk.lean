import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J` be a smooth almost complex structure on an open set `O ⊆ E`, and let `u` be `C²` on the
half-disk `D⁺ = {|z| < 1, Im z ≥ 0}`, with values in `O`, and `J`-holomorphic on its interior
`D⁺₀ = {|z| < 1, Im z > 0}`. Write `∂ₛu` for the derivative of `u` within `D⁺` in the real direction.
Then `z ↦ (u(z), ∂ₛu(z))` is holomorphic on `D⁺₀` for the tangent structure
`J^T(x, y)(a, b) = (J(x) a, J(x) b + DJ(x)[y] a)` on `O × E`. -/
theorem isJHolomorphicOn_tangent_fderivWithin_halfDisk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
      (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)) := by
  sorry

end FiniteEnergyPlane
