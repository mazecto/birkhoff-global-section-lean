import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Basic properties of the disk automorphism `φ(z) = e^{iα} (z - a) / (1 - ā z)` with `|a| < 1`
and `α` real. On the closed unit disk the denominator does not vanish and `φ` has complex derivative
`e^{iα} (1 - ā a) / (1 - ā z)²`. The map `φ` is injective on the closed unit disk and maps the open
and the closed unit disk onto themselves. On the unit circle it is a degree-one reparametrization:
some continuous `ψ : ℝ → ℝ` with `ψ (t + 1) = ψ t + 1` has `φ(e^{2πit}) = e^{2πiψ(t)}`. -/
theorem mobius_disk_automorphism (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (φ : ℂ → ℂ)
    (hφ : ∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) :
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      HasDerivAt φ (Complex.exp (α * Complex.I) * (1 - (starRingEnd ℂ) a * a) /
        (1 - (starRingEnd ℂ) a * z) ^ 2) z) ∧
    Set.InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧
    φ '' ball 0 1 = ball 0 1 ∧
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, φ (ccwLoop 1 t) = ccwLoop 1 (ψ t) := by
  sorry

end FiniteEnergyPlane
