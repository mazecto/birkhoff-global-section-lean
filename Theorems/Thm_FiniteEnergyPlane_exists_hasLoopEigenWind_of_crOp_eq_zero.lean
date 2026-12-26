import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `ζ` be a `1`-periodic solution of `∂ₛζ + J₀ ∂ₜζ + S ζ = 0` on a half-cylinder `s > s₁`, not
vanishing identically near the end, with `‖ζ(s, t)‖ ≤ C e^{δ₀ s}`, where `S` is exponentially
asymptotic to a symmetric loop `S∞`. Then there are `μ ≤ δ₀` and `k` such that `S∞` has eigenvalue
`μ` of winding `k`, and for all large `s` the loop `ζ(s, ·)` has winding number `k` and
`‖ζ(s, t)‖ ≤ E e^{μ s}`. -/
theorem exists_hasLoopEigenWind_of_crOp_eq_zero (s₁ : ℝ) (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S p i j) (Set.Ioi s₁ ×ˢ Set.univ))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (hζ : ContDiffOn ℝ ∞ ζ (Set.Ioi s₁ ×ˢ Set.univ))
    (hper : ∀ s > s₁, ∀ t : ℝ, S (s, t + 1) = S (s, t) ∧ ζ (s, t + 1) = ζ (s, t))
    (heq : ∀ s > s₁, ∀ t : ℝ, CauchyRiemannIndex.crOp S ζ (s, t) = 0)
    (hne : ∀ s₀ : ℝ, ∃ s ≥ s₀, ∃ t : ℝ, ζ (s, t) ≠ 0)
    (C δ₀ : ℝ) (hgrowth : ∀ s > s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (δ₀ * s)) :
    ∃ (μ : ℝ) (k : ℤ) (s₂ E : ℝ), μ ≤ δ₀ ∧ HasLoopEigenWind Sinf μ k ∧ 0 ≤ E ∧
      ∀ s ≥ s₂, HasLoopWind (fun t => vecToC (ζ (s, t))) k ∧
        ∀ t, ‖ζ (s, t)‖ ≤ E * Real.exp (μ * s) := by
  sorry

end FiniteEnergyPlane
