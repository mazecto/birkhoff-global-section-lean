import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Semi-Fredholm property of `D_σ η = D_S η + σ β η̄` for large `σ` (Wendl, § 5.5, p. 94, on the
cylinder with the trivial line bundle and `p = 2`, `n = 1`): let `S` be asymptotic to loops `S±`
of symmetric matrices, and let `β : ℝ × S¹ → ℂ` be smooth with bounded derivative, with `|β|` and
`1/|β|` bounded for large `|s|`. Then for all large `σ`, `D_σ : W^{1,2} → L²` has
finite-dimensional kernel and closed range. -/
theorem large_antilinear_semiFredholm (Splus Sminus : ℝ → Mat 1) (hSplus : IsSymLoop Splus)
    (hSminus : IsSymLoop Sminus) (S : ℝ × ℝ → Mat 1) (hS : IsAsymptoticTo S Splus Sminus)
    (β : ℝ × ℝ → ℂ) (hβ : ContDiff ℝ ∞ β) (hβper : ∀ s t, β (s, t + 1) = β (s, t))
    (hβC1 : ∃ C : ℝ, ∀ x, ‖fderiv ℝ β x‖ ≤ C)
    (hβends : ∃ (R c : ℝ), 0 < c ∧ ∀ s t, R ≤ |s| → c ≤ ‖β (s, t)‖ ∧ ‖β (s, t)‖ ≤ 1 / c) :
    ∃ σ₀ : ℝ, ∀ σ ≥ σ₀,
      FiniteDimensional ℝ (crKernel 2 (fun x => S x + σ • antilinearMat (β x))) ∧
      IsClosed (crRange 2 (fun x => S x + σ • antilinearMat (β x)) : Set (LpCyl 1 2)) := by
  sorry

end CauchyRiemannIndex
