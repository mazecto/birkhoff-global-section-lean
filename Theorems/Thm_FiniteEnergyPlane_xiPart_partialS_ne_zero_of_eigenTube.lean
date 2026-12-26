import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P = (x, T)` be a periodic Reeb orbit on a strictly star-shaped level, `v` a `ξ`-loop along
`P` that vanishes nowhere, and `κ < 0`. Suppose that for `s ≥ s₀`
`W(s, t) = proj H (x(τ) + e^{κs} (v(τ / T) + r))`, where `τ(s, t) - εTt - c → 0` and `r → 0` in
`C^∞`. Then for `s` large the `ξ`-part of `∂ₛW`, its projection
`π_W v = v - (dH(W) v / dH(W) W) W - λ₀(W)(v) R(W)` onto `ξ_W` along `W` and `R(W)`, vanishes
nowhere. -/
theorem xiPart_partialS_ne_zero_of_eigenTube {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (κ ε c s₀ : ℝ) (hκ : κ < 0)
    (v : ℝ → V n) (hv : IsXiLoop P v) (hv0 : ∀ t : ℝ, v t ≠ 0)
    (τ : ℝ × ℝ → ℝ) (r : ℝ × ℝ → V n) (W : ℝ × ℝ → V n)
    (hτ : TendstoZeroCInfty (fun p : ℝ × ℝ => τ p - ε * P.T * p.2 - c))
    (hr : TendstoZeroCInfty r)
    (hW : ∀ s ≥ s₀, ∀ t : ℝ, W (s, t) =
      proj H (P.x (τ (s, t)) + Real.exp (κ * s) • (v (τ (s, t) / P.T) + r (s, t)))) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      let w := W (s, t)
      let d := fderiv ℝ W (s, t) (1, 0)
      d - (fderiv ℝ H w d / fderiv ℝ H w w) • w - liouville w d • reeb H w ≠ 0 := by
  sorry

end FiniteEnergyPlane
