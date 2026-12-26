import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- An `L²` estimate for a large antilinear perturbation with only negative zeros, in the setting
of Wendl § 5.5 (p. 94) on the cylinder with the trivial line bundle and `p = 2`: let `D_S` (`n = 1`) be asymptotic to
loops `S±` of symmetric matrices, and let `β : ℝ × S¹ → ℂ` be smooth with bounded derivative, with
`|β|` and `1/|β|` bounded for large `|s|`, whose zeros (mod `t ↦ t + 1`) are the finite set `Z⁻`,
such that on a disc of radius `r` around each zero `ζ` the operator is `∂̄` (`S = 0`) and
`β(ζ + z) = z̄`. Put `D_σ η = D_S η + σ β η̄`. Then there are `σ₀` and `C` with
`‖η‖²_{L²} ≤ (C / σ) ‖D_σ η‖²_{L²}` for all `σ ≥ σ₀` and all `η ∈ W^{1,2}`. -/
theorem large_antilinear_l2_estimate (Splus Sminus : ℝ → Mat 1) (hSplus : IsSymLoop Splus)
    (hSminus : IsSymLoop Sminus) (S : ℝ × ℝ → Mat 1) (hS : IsAsymptoticTo S Splus Sminus)
    (β : ℝ × ℝ → ℂ) (hβ : ContDiff ℝ ∞ β) (hβper : ∀ s t, β (s, t + 1) = β (s, t))
    (hβC1 : ∃ C : ℝ, ∀ x, ‖fderiv ℝ β x‖ ≤ C)
    (hβends : ∃ (R c : ℝ), 0 < c ∧ ∀ s t, R ≤ |s| → c ≤ ‖β (s, t)‖ ∧ ‖β (s, t)‖ ≤ 1 / c)
    (Zminus : Finset (ℝ × ℝ))
    (hzero : ∀ x : ℝ × ℝ, β x = 0 ↔ ∃ ζ ∈ Zminus, ∃ m : ℤ, x = (ζ.1, ζ.2 + m))
    (r : ℝ) (hr : 0 < r)
    (hminusZ : ∀ ζ ∈ Zminus, ∀ z : ℂ, ‖z‖ < r →
      β (ζ.1 + z.re, ζ.2 + z.im) = (starRingEnd ℂ) z ∧ S (ζ.1 + z.re, ζ.2 + z.im) = 0) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀, ∀ w ∈ W1p 2 1,
      eLpNorm (w.1 : ℝ × ℝ → Vec 1) 2 cylMeasure ^ 2 ≤
        ENNReal.ofReal (C / σ) *
          eLpNorm (crApply (fun x => S x + σ • antilinearMat (β x)) w) 2 cylMeasure ^ 2 := by
  sorry

end CauchyRiemannIndex
