import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff RealInnerProductSpace

/-- Stage of Wendl, Prop. 4.8.2 / Hryniewicz, Thm. 2.11: let `ζ` solve the linear Cauchy–Riemann
equation on a half-cylinder with `S → S∞` exponentially. With `F(s) = ∫₀¹ |ζ(s,t)|² dt`,
`α(s) = ⟨ζ, ∂ₛζ⟩_{L²} / F(s)` and `q(s) = ‖∂ₛζ‖²_{L²} / F(s) - α(s)²`, suppose that for `s ≥ s₁`,
`F > 0`, `|α(s) - μ| ≤ K e^{-as}` and `∫ₛᵀ q ≤ K e^{-as}`. Then `η = ∂ₛζ - μζ` satisfies
`‖η(s)‖²_{L²} ≤ K' e^{-bs} F(s)` and `‖∂ₛη(s)‖²_{L²} ≤ K' F(s)` for large `s`. -/
theorem halfCyl_eta_bounds {n : ℕ} (S : ℝ × ℝ → CauchyRiemannIndex.Mat n)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec n) (hζ : IsHalfCylSolution S ζ)
    (μ a K s₁ : ℝ) (ha : 0 < a) (hs₁ : 0 < s₁)
    (hF : ∀ s ≥ s₁, 0 < ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2)
    (hα : ∀ s ≥ s₁,
      |(∫ t in (0:ℝ)..1, ⟪ζ (s, t), fderiv ℝ ζ (s, t) (1, 0)⟫) / (∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2)
        - μ| ≤ K * Real.exp (-(a * s)))
    (hq : ∀ s ≥ s₁, ∀ T ≥ s, ∫ x in s..T,
        ((∫ t in (0:ℝ)..1, ‖fderiv ℝ ζ (x, t) (1, 0)‖ ^ 2) / (∫ t in (0:ℝ)..1, ‖ζ (x, t)‖ ^ 2) -
          ((∫ t in (0:ℝ)..1, ⟪ζ (x, t), fderiv ℝ ζ (x, t) (1, 0)⟫) /
            (∫ t in (0:ℝ)..1, ‖ζ (x, t)‖ ^ 2)) ^ 2) ≤ K * Real.exp (-(a * s))) :
    ∃ s₀ : ℝ, ∃ b > 0, ∃ K' : ℝ, ∀ s ≥ s₀,
      ∫ t in (0:ℝ)..1, ‖fderiv ℝ ζ (s, t) (1, 0) - μ • ζ (s, t)‖ ^ 2 ≤
        K' * Real.exp (-(b * s)) * ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 ∧
      ∫ t in (0:ℝ)..1, ‖fderiv ℝ (fun p => fderiv ℝ ζ p (1, 0) - μ • ζ p) (s, t) (1, 0)‖ ^ 2 ≤
        K' * ∫ t in (0:ℝ)..1, ‖ζ (s, t)‖ ^ 2 := by sorry

end FiniteEnergyPlane
