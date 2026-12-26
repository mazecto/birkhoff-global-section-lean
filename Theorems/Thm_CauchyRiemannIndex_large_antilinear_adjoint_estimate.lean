import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Wendl, § 5.5 (p. 94), with the assumptions of Proposition 5.24, on the cylinder with the
trivial line bundle: let `D_S` (`n = 1`) be asymptotic to loops `S±` of symmetric matrices, and let
`β : ℝ × S¹ → ℂ` be smooth with bounded derivative, with `|β|` and `1/|β|` bounded for large `|s|`,
whose zeros (mod `t ↦ t + 1`) are the finite set `Z⁺`, such that on a disc of radius `r` around each
zero `ζ` one has `S = 0` and `β(ζ + z) = z`. Then for all large `σ`, every test section `φ`
satisfies `‖φ‖₂ ≤ ‖D_σ^* φ‖₂`, where `D_σ^* φ = -∂ₛφ + J₀ ∂ₜφ + (S + σ A(β))ᵀ φ` is the formal
adjoint of `D_σ = D_S + σ β ·̄`. -/
theorem large_antilinear_adjoint_estimate (Splus Sminus : ℝ → Mat 1)
    (hSplus : IsSymLoop Splus) (hSminus : IsSymLoop Sminus)
    (S : ℝ × ℝ → Mat 1) (hS : IsAsymptoticTo S Splus Sminus)
    (β : ℝ × ℝ → ℂ) (hβ : ContDiff ℝ ∞ β) (hβper : ∀ s t, β (s, t + 1) = β (s, t))
    (hβC1 : ∃ C : ℝ, ∀ x, ‖fderiv ℝ β x‖ ≤ C)
    (hβends : ∃ (R c : ℝ), 0 < c ∧ ∀ s t, R ≤ |s| → c ≤ ‖β (s, t)‖ ∧ ‖β (s, t)‖ ≤ 1 / c)
    (Zplus : Finset (ℝ × ℝ)) (hZ : ∀ ζ ∈ Zplus, 0 ≤ ζ.2 ∧ ζ.2 < 1)
    (hzero : ∀ x : ℝ × ℝ, β x = 0 ↔ ∃ ζ ∈ Zplus, ∃ m : ℤ, x = (ζ.1, ζ.2 + m))
    (r : ℝ) (hr : 0 < r)
    (hplusZ : ∀ ζ ∈ Zplus, ∀ z : ℂ, ‖z‖ < r →
      β (ζ.1 + z.re, ζ.2 + z.im) = z ∧ S (ζ.1 + z.re, ζ.2 + z.im) = 0) :
    ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, ∀ φ : ℝ × ℝ → Vec 1, IsTestSection φ →
      ∫ x, ‖φ x‖ ^ 2 ∂cylMeasure ≤
        ∫ x, ‖-partialS φ x + Matrix.toEuclideanLin (J₀ 1) (partialT φ x) +
          Matrix.toEuclideanLin (S x + σ • antilinearMat (β x))ᵀ (φ x)‖ ^ 2 ∂cylMeasure := by
  sorry

end CauchyRiemannIndex
