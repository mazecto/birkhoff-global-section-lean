import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Uniform `L^p` bound for tangential difference quotients of the first derivatives near a
boundary point of a totally real boundary, `p > 2`. Let `J` be a smooth almost complex structure
on an open set `O` of a finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace.
For `ρ > 0` put `D⁺_ρ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous
on `D⁺_ρ` with values in `O`, `C^∞` and `J`-holomorphic on `D₀`, with `u(z) ∈ L` and
`E = L ⊕ J(u(z)) L` for real `z ∈ D⁺_ρ`, and with `Du ∈ L^p(D₀)`. Then for every real `x₀` with
`|x₀| < ρ` there are `δ > 0` and `C` such that for every real `h` with `0 < |h| < δ` the
difference quotients `h⁻¹ (∂ₛu(z + h) - ∂ₛu(z))` and `h⁻¹ (∂ₜu(z + h) - ∂ₜu(z))` have
`L^p` norms with sum at most `C` on the upper half-ball `{|z - x₀| < δ, Im z > 0}`. -/
theorem exists_eLpNorm_diffQuot_fderiv_halfBall_le_of_isJHolomorphicOn {E : Type*}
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
    (x₀ : ℝ) (hx₀ : |x₀| < ρ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) δ ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  sorry

end FiniteEnergyPlane
