import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Energy decay at a boundary puncture of a pseudoholomorphic half-disk with linear totally real
boundary condition. Under the hypotheses of the boundary removable singularity theorem (`u`
continuous on `D⁺ = {|z| < ρ, Im z ≥ 0}` with values in `O`, smooth on `D⁺ \ {0}`, `J`-holomorphic
on `D₀ = {|z| < ρ, Im z > 0}`, `u(x) ∈ L` and `E = L ⊕ J(u(x)) L` for real `x`, finite energy on
`D₀` and `|z| ‖Du(z)‖` bounded on `D₀`), the energy of `u` on the half-disk of radius `s` decays
like a positive power of `s`: there are `μ > 0`, `0 < r ≤ ρ` and `K` with
`∫_{|z|<s, Im z>0} ‖Du‖² ≤ K s^{2μ}` for all `0 < s ≤ r`. -/
theorem exists_lintegral_halfDisk_le_rpow_of_puncture {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u ({z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} \ {0}))
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hE : ∫⁻ z in {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∃ K : ℝ, ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in {z : ℂ | ‖z‖ < s ∧ 0 < z.im}, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤
        ENNReal.ofReal (K * s ^ (2 * μ)) := by
  sorry

end FiniteEnergyPlane
