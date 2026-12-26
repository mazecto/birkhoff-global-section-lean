import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff RealInnerProductSpace

/-- Stage of Wendl, Prop. 4.8.2 / Hryniewicz, Thm. 2.11: under the hypotheses of
`halfCyl_asymptotic_formula`, put `F(s) = ∫₀¹ |ζ(s,t)|² dt`, `α(s) = ⟨ζ, ∂ₛζ⟩_{L²} / F(s)` and
`q(s) = ‖∂ₛζ‖²_{L²} / F(s) - α(s)²`. Then `F > 0` for large `s`, `α` converges exponentially fast to
some `μ ≤ δ₀`, the tail integrals of `q` decay exponentially, `η = ∂ₛζ - μζ` satisfies
`‖η(s)‖²_{L²} ≤ K e^{-as} F(s)` and `‖∂ₛη(s)‖²_{L²} ≤ K F(s)`. -/
theorem halfCyl_alpha_eta_bounds {n : ℕ} (S : ℝ × ℝ → CauchyRiemannIndex.Mat n)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec n) (hζ : IsHalfCylSolution S ζ)
    (hne : ∃ p : ℝ × ℝ, 0 < p.1 ∧ ζ p ≠ 0)
    (C δ₀ : ℝ) (hgrowth : ∀ s > 0, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (δ₀ * s)) :
    ∃ μ : ℝ, μ ≤ δ₀ ∧ ∃ s₀ > 0, ∃ a > 0, ∃ K : ℝ, ∀ s ≥ s₀,
      0 < ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 ∧
      |(∫ t in (0:ℝ)..1, ⟪ζ (s, t), fderiv ℝ ζ (s, t) (1, 0)⟫) / (∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2)
        - μ| ≤ K * Real.exp (-(a * s)) ∧
      (∀ T ≥ s, ∫ x in s..T,
        ((∫ t in (0:ℝ)..1, ‖fderiv ℝ ζ (x, t) (1, 0)‖ ^ 2) / (∫ t in (0:ℝ)..1, ‖ζ (x, t)‖ ^ 2) -
          ((∫ t in (0:ℝ)..1, ⟪ζ (x, t), fderiv ℝ ζ (x, t) (1, 0)⟫) /
            (∫ t in (0:ℝ)..1, ‖ζ (x, t)‖ ^ 2)) ^ 2) ≤ K * Real.exp (-(a * s))) ∧
      ∫ t in (0:ℝ)..1, ‖fderiv ℝ ζ (s, t) (1, 0) - μ • ζ (s, t)‖ ^ 2 ≤
        K * Real.exp (-(a * s)) * ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 ∧
      ∫ t in (0:ℝ)..1, ‖fderiv ℝ (fun p => fderiv ℝ ζ p (1, 0) - μ • ζ p) (s, t) (1, 0)‖ ^ 2 ≤
        K * ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 := by sorry

end FiniteEnergyPlane
