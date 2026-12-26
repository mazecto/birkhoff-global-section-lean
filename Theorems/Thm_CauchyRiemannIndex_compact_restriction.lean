import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, p. 74 (the compact inclusion `W^{1,p}(Σ_R) ↪ L^p(Σ_R)` used after Lemma 4.13), on
`Σ_R = [-R, R] × S¹`: for `1 < p < ∞`, every sequence of test sections bounded in `W^{1,p}`
has a subsequence that is Cauchy in `L^p([-R, R] × S¹)`. -/
theorem compact_restriction (n : ℕ) (p : ℝ≥0∞) (hp : 1 < p) (hp' : p ≠ ⊤) (R : ℝ)
    (u : ℕ → ℝ × ℝ → Vec n) (hu : ∀ k, IsTestSection (u k)) (hb : ∀ k, w1pNorm p (u k) ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      eLpNorm (u (φ i) - u (φ j)) p (cylMeasure.restrict (Set.Icc (-R) R ×ˢ Set.univ)) < ε := by
  sorry

end CauchyRiemannIndex
