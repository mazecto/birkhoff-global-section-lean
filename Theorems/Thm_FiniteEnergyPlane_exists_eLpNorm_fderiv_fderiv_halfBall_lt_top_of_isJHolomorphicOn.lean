import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Second derivatives in `L^p` near a boundary point of a totally real boundary, `p > 2`. Let `J`
be a smooth almost complex structure on an open set `O` of a finite-dimensional real vector space
`E`, and `L ⊆ E` a linear subspace. For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and
`D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous on `D⁺_ρ` with values in `O`, `C^∞` and
`J`-holomorphic on `D₀`, with `u(z) ∈ L` and `E = L ⊕ J(u(z)) L` for real `z ∈ D⁺_ρ`, and with
`Du ∈ L^p(D₀)`. Then for every direction `e ∈ ℂ` and every real `x₀` with `|x₀| < ρ` there is
`δ > 0` with `D(Du(·) e) ∈ L^p` on the upper half-ball `{|z - x₀| < δ, Im z > 0}`. -/
theorem exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤)
    (e : ℂ) (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) < ⊤ := by
  sorry

end FiniteEnergyPlane
