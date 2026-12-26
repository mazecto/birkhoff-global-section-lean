import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P = (x, T)` be a periodic Reeb orbit on a strictly star-shaped level, `v` a `ξ`-loop along
`P`, and `κ < 0`. Suppose that for `s ≥ s₀`
`W(s, t) = proj H (x(τ) + e^{κs} (v(τ / T) + r))`, where `τ(s, t) - εTt - c → 0` and `r → 0` in
`C^∞`. Then for every `δ > 0` there is `s₁` such that for all `s ≥ s₁` and all `t`:
`W(s, t)` is within `δ` of `x(τ(s, t))`, and the `ξ`-part of `∂ₛW`, its projection
`π_W d = d - (dH(W) d / dH(W) W) W - λ₀(W)(d) R(W)` onto `ξ_W` along `W` and `R(W)`, equals
`σ κ (v(τ(s, t) / T) + e)` for some `σ > 0` and some `e` with `‖e‖ ≤ δ`. -/
theorem exists_xiPart_partialS_eq_of_eigenTube {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (κ ε c s₀ : ℝ) (hκ : κ < 0)
    (v : ℝ → V n) (hv : IsXiLoop P v)
    (τ : ℝ × ℝ → ℝ) (r : ℝ × ℝ → V n) (W : ℝ × ℝ → V n)
    (hτ : TendstoZeroCInfty (fun p : ℝ × ℝ => τ p - ε * P.T * p.2 - c))
    (hr : TendstoZeroCInfty r)
    (hW : ∀ s ≥ s₀, ∀ t : ℝ, W (s, t) =
      proj H (P.x (τ (s, t)) + Real.exp (κ * s) • (v (τ (s, t) / P.T) + r (s, t))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖W (s, t) - P.x (τ (s, t))‖ ≤ δ ∧
      ∃ σ > 0, ∃ e : V n, ‖e‖ ≤ δ ∧
        let w := W (s, t)
        let d := fderiv ℝ W (s, t) (1, 0)
        d - (fderiv ℝ H w d / fderiv ℝ H w w) • w - liouville w d • reeb H w =
          (σ * κ) • (v (τ (s, t) / P.T) + e) := by
  sorry

end FiniteEnergyPlane
