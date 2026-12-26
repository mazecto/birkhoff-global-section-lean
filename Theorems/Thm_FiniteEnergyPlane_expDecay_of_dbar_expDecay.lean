import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `f, g : ℝ × ℝ → ℝ` be `1`-periodic in `t` for `s ≥ s₀` and tend to `0` in `C^∞` as
`s → +∞`. If the Cauchy–Riemann defect of `f + i g` decays exponentially,
`|∂ₛf - ∂ₜg| + |∂ₜf + ∂ₛg| ≤ C e^{-δs}` with `δ > 0`, then `f` and `g` decay exponentially:
`|f|, |g| ≤ C' e^{-δ' s}` for some `δ' > 0`. -/
theorem expDecay_of_dbar_expDecay (f g : ℝ × ℝ → ℝ) (hf : TendstoZeroCInfty f)
    (hg : TendstoZeroCInfty g) (δ C s₀ : ℝ) (hδ : 0 < δ)
    (hper : ∀ s ≥ s₀, ∀ t : ℝ, f (s, t + 1) = f (s, t) ∧ g (s, t + 1) = g (s, t))
    (hdbar : ∀ s ≥ s₀, ∀ t : ℝ,
      |fderiv ℝ f (s, t) (1, 0) - fderiv ℝ g (s, t) (0, 1)| +
        |fderiv ℝ f (s, t) (0, 1) + fderiv ℝ g (s, t) (1, 0)| ≤ C * Real.exp (-(δ * s))) :
    ∃ δ' > 0, ∃ C' s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      |f (s, t)| ≤ C' * Real.exp (-(δ' * s)) ∧ |g (s, t)| ≤ C' * Real.exp (-(δ' * s)) := by
  sorry

end FiniteEnergyPlane
