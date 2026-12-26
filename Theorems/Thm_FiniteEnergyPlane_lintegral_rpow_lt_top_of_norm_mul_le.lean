import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Higher integrability from a `1/|z|` bound and power decay of the `L²` mass. Let `g ≥ 0` be
measurable on the disc of radius `r > 0` about `0`, with `|z| g(z) ≤ C` for `0 < |z| < r` and
`∫_{|z| < s} g² ≤ K s^{2μ}` for `0 < s ≤ r`, where `μ > 0`. Then `∫_{|z| < r} g^p < ∞` for every
`2 ≤ p < 2 + 2μ`. -/
theorem lintegral_rpow_lt_top_of_norm_mul_le (g : ℂ → ℝ) {r C K μ : ℝ} (hr : 0 < r)
    (hμ : 0 < μ) (hg0 : ∀ z, 0 ≤ g z) (hg : AEMeasurable g (volume.restrict (ball 0 r)))
    (hbd : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ‖z‖ * g z ≤ C)
    (hdec : ∀ s : ℝ, 0 < s → s ≤ r →
      ∫⁻ z in ball 0 s, ENNReal.ofReal (g z ^ 2) ≤ ENNReal.ofReal (K * s ^ (2 * μ)))
    (p : ℝ) (hp2 : 2 ≤ p) (hp : p < 2 + 2 * μ) :
    ∫⁻ z in ball 0 r, ENNReal.ofReal (g z ^ p) < ⊤ := by
  sorry

end FiniteEnergyPlane
