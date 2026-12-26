import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Stage of Wendl, Prop. 4.8.2 / Hryniewicz, Thm. 2.11: under the hypotheses of
`halfCyl_asymptotic_formula`, there are an eigenvalue `μ ≤ δ₀` and an eigenfunction `e` of
`-J₀ ∂ₜ - S∞` such that the rescaled solution `χ(s, t) = e^{-μs} ζ(s, t)` converges to `e(t)`
exponentially fast in `C⁰`, and `χ`, `∂ₛχ`, `∂ₜχ` are uniformly bounded for large `s`. -/
theorem halfCyl_rescaled_exp_conv {n : ℕ} (S : ℝ × ℝ → CauchyRiemannIndex.Mat n)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) (hSper : ∀ s t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec n) (hζ : IsHalfCylSolution S ζ)
    (hne : ∃ p : ℝ × ℝ, 0 < p.1 ∧ ζ p ≠ 0)
    (C δ₀ : ℝ) (hgrowth : ∀ s > 0, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (δ₀ * s)) :
    ∃ μ : ℝ, μ ≤ δ₀ ∧ ∃ e : ℝ → CauchyRiemannIndex.Vec n, IsLoopEigen Sinf μ e ∧
      ∃ s₀ > 0, ∃ M b K : ℝ, 0 < b ∧ ∀ s ≥ s₀, ∀ t : ℝ,
        ‖Real.exp (-(μ * s)) • ζ (s, t) - e t‖ ≤ K * Real.exp (-(b * s)) ∧
        ‖Real.exp (-(μ * s)) • ζ (s, t)‖ ≤ M ∧
        ‖fderiv ℝ (fun p : ℝ × ℝ => Real.exp (-(μ * p.1)) • ζ p) (s, t) (1, 0)‖ ≤ M ∧
        ‖fderiv ℝ (fun p : ℝ × ℝ => Real.exp (-(μ * p.1)) • ζ p) (s, t) (0, 1)‖ ≤ M := by sorry

end FiniteEnergyPlane
