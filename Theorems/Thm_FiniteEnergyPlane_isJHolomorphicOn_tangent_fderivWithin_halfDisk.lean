import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_tangent

section




namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem isJHolomorphicOn_tangent_fderivWithin_halfDisk_aux {E : Type*} [NormedAddCommGroup E]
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
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} :=
    (isOpen_lt continuous_norm continuous_const).and (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆ {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, hz.2.le⟩
  have hH := JHolomorphic.isJHolomorphicOn_tangent J O hJ _ hopen u (hu.mono hsub) hhol
    (hmaps.mono_left hsub) 1
  intro z hz
  have heq : (fun w => (u w, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} w 1)) =ᶠ[𝓝 z]
      (fun w => (u w, fderiv ℝ u w 1)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hw) hsub)]
  obtain ⟨hdiff, hdb⟩ := hH z hz
  refine ⟨heq.differentiableAt_iff.2 hdiff, ?_⟩
  unfold JHolomorphic.dbarJ at hdb ⊢
  have hval : fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z = fderiv ℝ u z :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hz) hsub)
  rw [heq.fderiv_eq]
  simpa only [hval] using hdb

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E]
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
      (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)) :=
  isJHolomorphicOn_tangent_fderivWithin_halfDisk_aux J O hJ u hu hhol hmaps

end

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
  first
  | exact _root_.solution J O hJ u hu hhol hmaps
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
