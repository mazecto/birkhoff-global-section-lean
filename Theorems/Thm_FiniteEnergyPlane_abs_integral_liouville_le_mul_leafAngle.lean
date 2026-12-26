import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- The action of a transverse curve is controlled by the angle swept by the exit points of the leaves it
crosses. Let `e : ℂ → V 1` be smooth, with characteristic field vanishing at `z₀` in the open unit disk,
every leaf of the closed unit disk issuing from `z₀` and reaching the unit circle, and `e*λ₀(i z) > 0` on
the unit circle. Let `E : ℂ → ℂ` be the identity on the unit circle and constant along characteristic
leaves, and let `K` be a compact subset of the closed unit disk not containing `z₀`. There is a constant
`C` such that for every `C¹` curve `c` that maps `[a, b]` into `K` transversally to the characteristic
field (`e*λ₀(c') ≠ 0`), and every continuous `L` on `[a, b]` with `E(c t) = e^{2πi L(t)}`, the action
`∫_a^b e*λ₀(c'(t)) dt` is at most `C |L b - L a|` in absolute value. -/
theorem abs_integral_liouville_le_mul_leafAngle (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (E : ℂ → ℂ) (hE₁ : ∀ z ∈ sphere (0 : ℂ) 1, E z = z)
    (hEL : ∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) :
    ∃ C : ℝ, ∀ (c : ℝ → ℂ) (L : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 1 c →
      (∀ t ∈ Icc a b, c t ∈ K) →
      (∀ t ∈ Icc a b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
      ContinuousOn L (Icc a b) → (∀ t ∈ Icc a b, E (c t) = ccwLoop 1 (L t)) →
      |∫ t in a..b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))| ≤ C * |L b - L a| := by
  sorry

end FiniteEnergyPlane
