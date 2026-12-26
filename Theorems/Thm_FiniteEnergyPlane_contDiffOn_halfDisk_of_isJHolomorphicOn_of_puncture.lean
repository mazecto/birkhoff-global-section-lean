import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Removable puncture on the boundary of a pseudoholomorphic half-disk with linear totally real
boundary condition. Let `J` be a smooth almost complex structure on an open set `O` of a
finite-dimensional real vector space `E`, and `L ⊆ E` a linear subspace. For `ρ > 0` put
`D⁺ = {|z| < ρ, Im z ≥ 0}` and `D₀ = {|z| < ρ, Im z > 0}`. Let `u` be continuous on `D⁺` with values
in `O`, smooth on `D⁺ \ {0}` (up to the real axis), `J`-holomorphic on `D₀`, with `u(z) ∈ L` and
`E = L ⊕ J(u(z)) L` for real `z ∈ D⁺`, with `∫_{D₀} ‖Du‖² < ∞` and with `|z| ‖Du(z)‖` bounded on
`D₀`. Then `u` is smooth on `{|z| < r, Im z ≥ 0}` for some `r > 0`, including at the point `0`. -/
theorem contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture {E : Type*} [NormedAddCommGroup E]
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
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} := by
  sorry

end FiniteEnergyPlane
