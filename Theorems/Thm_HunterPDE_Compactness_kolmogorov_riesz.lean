import Mathlib

open MeasureTheory
open scoped ENNReal

namespace HunterPDE.Compactness

/-- Theorem 1.15 of Hunter, *Notes on PDEs* (revised 6/18/2014), pp. 6–7 (Kolmogorov–Riesz,
Riesz–Tamarkin, Fréchet–Kolmogorov): for `1 ≤ p < ∞`, a subset `F` of `Lᵖ(ℝⁿ)` is precompact
(its closure is compact) if and only if
(1) `F` is bounded: `‖f‖_{Lᵖ} ≤ M` for all `f ∈ F`;
(2) `F` is tight: for every `ε > 0` there is `R` with `(∫_{|x|>R} |f|ᵖ dx)^{1/p} < ε` for all `f ∈ F`;
(3) `F` is `Lᵖ`-equicontinuous: for every `ε > 0` there is `δ > 0` such that `|h| < δ` implies
`(∫_{ℝⁿ} |f(x + h) − f(x)|ᵖ dx)^{1/p} < ε` for all `f ∈ F`.
The `Lᵖ` norms over `{|x| > R}` and of the translation difference are written with `eLpNorm`,
which for `1 ≤ p < ∞` is `(∫ |·|ᵖ)^{1/p}`. -/
theorem kolmogorov_riesz {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (F : Set (Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin n))))) :
    IsCompact (closure F) ↔
      ((∃ M : ℝ, ∀ f ∈ F, ‖f‖ ≤ M) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ f ∈ F,
          eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℝ) p
            (volume.restrict {x : EuclideanSpace ℝ (Fin n) | R < ‖x‖}) < ENNReal.ofReal ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ < δ → ∀ f ∈ F,
          eLpNorm (fun x => (f : EuclideanSpace ℝ (Fin n) → ℝ) (x + h) -
            (f : EuclideanSpace ℝ (Fin n) → ℝ) x) p volume < ENNReal.ofReal ε)) := by sorry

end HunterPDE.Compactness
