import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `S` be exponentially asymptotic to a symmetric loop `S∞` on a half-cylinder `s > s₁`, with
every eigenvalue `μ` of `S∞` of winding `k` satisfying `μ < δ, k ≤ 1` or `δ < μ, 2 ≤ k`. Let `νe, ν`
be `1`-periodic solutions of `∂ₛζ + J₀ ∂ₜζ + S ζ = 0` there, with `νe` bounded and of winding number
`1` on large loops, `ν = Y(e^{2π(s+it)}) νe` as complex numbers, and
`‖ν‖ ≤ C₀ e^{δ s} + c₀ ‖νe‖`. If `Y : ℂ → ℂ` is smooth with `|∂ₛY + i ∂ₜY| ≤ M |Y|` locally, then
`Y` vanishes identically or has no zeros. -/
theorem forall_eq_zero_or_forall_ne_zero_of_mul_crOp_eq_zero (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y)
    (hM : ∀ z₀ : ℂ, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ ρ,
      ‖fderiv ℝ Y z 1 + Complex.I * fderiv ℝ Y z Complex.I‖ ≤ M * ‖Y z‖)
    (s₁ : ℝ) (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S p i j) (Set.Ioi s₁ ×ˢ Set.univ))
    (hSper : ∀ s > s₁, ∀ t : ℝ, S (s, t + 1) = S (s, t))
    (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d) (δ : ℝ)
    (hwinS : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k →
      (μ < δ ∧ k ≤ 1) ∨ (δ < μ ∧ 2 ≤ k))
    (νe ν : ℝ × ℝ → CauchyRiemannIndex.Vec 1)
    (hνe : ContDiffOn ℝ ∞ νe (Set.Ioi s₁ ×ˢ Set.univ))
    (hν : ContDiffOn ℝ ∞ ν (Set.Ioi s₁ ×ˢ Set.univ))
    (hνep : ∀ s > s₁, ∀ t : ℝ, νe (s, t + 1) = νe (s, t))
    (hνp : ∀ s > s₁, ∀ t : ℝ, ν (s, t + 1) = ν (s, t))
    (heqe : ∀ s > s₁, ∀ t : ℝ, CauchyRiemannIndex.crOp S νe (s, t) = 0)
    (heq : ∀ s > s₁, ∀ t : ℝ, CauchyRiemannIndex.crOp S ν (s, t) = 0)
    (B : ℝ) (hB : ∀ s > s₁, ∀ t : ℝ, ‖νe (s, t)‖ ≤ B)
    (s₂ : ℝ) (hw : ∀ s ≥ s₂, HasLoopWind (fun t => vecToC (νe (s, t))) 1)
    (hrel : ∀ s > s₁, ∀ t : ℝ, vecToC (ν (s, t)) = Y (cylInf s t) * vecToC (νe (s, t)))
    (C₀ c₀ : ℝ) (hgrow : ∀ s > s₁, ∀ t : ℝ,
      ‖ν (s, t)‖ ≤ C₀ * Real.exp (δ * s) + c₀ * ‖νe (s, t)‖) :
    (∀ z, Y z = 0) ∨ ∀ z, Y z ≠ 0 := by
  sorry

end FiniteEnergyPlane
