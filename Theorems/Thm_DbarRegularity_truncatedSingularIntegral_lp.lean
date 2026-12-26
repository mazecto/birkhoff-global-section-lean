import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff

/-- Stein, *Singular Integrals*, Chapter II, § 3.2, Theorem 2 (p. 35): let `K` on `ℝ^d` satisfy
`|K(x)| ≤ B |x|^{-d}` for `x ≠ 0`, `∫_{|x| ≥ 2|y|} |K(x - y) - K(x)| dx ≤ B` for `y ≠ 0`
(conditions (18)), and `∫_{R₁ < |x| < R₂} K(x) dx = 0` for `0 < R₁ < R₂` (condition (19)). For
`1 < p < ∞` and `f ∈ L^p` let `T_ε f (x) = ∫_{|y| ≥ ε} f(x - y) K(y) dy`. Then
`‖T_ε f‖_p ≤ A_p ‖f‖_p` with `A_p` independent of `f` and `ε` (inequality (21)), and for each
`f ∈ L^p` the limit `T f = lim_{ε → 0} T_ε f` exists in `L^p` and also satisfies (21). -/
theorem truncatedSingularIntegral_lp {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℂ) (B : ℝ)
    (hKm : AEStronglyMeasurable K volume)
    (hK1 : ∀ x, x ≠ 0 → ‖K x‖ ≤ B / ‖x‖ ^ d)
    (hK2 : ∀ y, y ≠ 0 → ∫⁻ x in {x | 2 * ‖y‖ ≤ ‖x‖}, ‖K (x - y) - K x‖ₑ ≤ ENNReal.ofReal B)
    (hK3 : ∀ R₁ R₂ : ℝ, 0 < R₁ → R₁ < R₂ → ∫ x in {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂}, K x = 0)
    (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ≥0,
      (∀ ε : ℝ, 0 < ε → ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun x => ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y) (ENNReal.ofReal p) volume
          ≤ A * eLpNorm f (ENNReal.ofReal p) volume) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f (ENNReal.ofReal p) volume →
        ∃ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g (ENNReal.ofReal p) volume ∧
          Tendsto (fun ε : ℝ => eLpNorm
              ((fun x => ∫ y in {y | ε ≤ ‖y‖}, f (x - y) * K y) - g) (ENNReal.ofReal p) volume)
            (𝓝[>] 0) (𝓝 0) ∧
          eLpNorm g (ENNReal.ofReal p) volume ≤ A * eLpNorm f (ENNReal.ofReal p) volume := by sorry

end DbarRegularity
