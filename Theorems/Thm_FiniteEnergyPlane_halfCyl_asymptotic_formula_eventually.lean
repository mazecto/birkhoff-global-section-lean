import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Asymptotic formula for linear Cauchy–Riemann equations on an end `(s₁, ∞) × ℝ/ℤ`, with data
given only there: let `S` be smooth and `1`-periodic in `t` for `s > s₁` with `S(s, t) - S∞(t)`
decaying like `e^{-ds}` in `C^∞` (`d > 0`, `S∞` a smooth symmetric loop), and let `ζ` be a smooth
`1`-periodic solution of `∂ₛζ + J₀ ∂ₜζ + S ζ = 0` on `s > s₁` which does not vanish identically
on any `[s₀, ∞) × ℝ` and satisfies `‖ζ(s, t)‖ ≤ C e^{δ₀ s}` for `s > s₁`. Then there are an
eigenvalue `μ ≤ δ₀` of `-J₀ ∂ₜ - S∞` and an eigenfunction `e` with `e^{-μs} ζ(s, t) - e(t) → 0`
in `C^∞`. -/
theorem halfCyl_asymptotic_formula_eventually {n : ℕ} (s₁ : ℝ)
    (S : ℝ × ℝ → CauchyRiemannIndex.Mat n)
    (hS : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => S p i j) (Set.Ioi s₁ ×ˢ Set.univ))
    (Sinf : ℝ → CauchyRiemannIndex.Mat n) (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (d : ℝ) (hd : 0 < d) (hSas : IsExpAsymptoticTo S Sinf d)
    (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec n) (hζ : ContDiffOn ℝ ∞ ζ (Set.Ioi s₁ ×ˢ Set.univ))
    (hper : ∀ s > s₁, ∀ t : ℝ, S (s, t + 1) = S (s, t) ∧ ζ (s, t + 1) = ζ (s, t))
    (heq : ∀ s > s₁, ∀ t : ℝ, CauchyRiemannIndex.crOp S ζ (s, t) = 0)
    (hne : ∀ s₀ : ℝ, ∃ s ≥ s₀, ∃ t : ℝ, ζ (s, t) ≠ 0)
    (C δ₀ : ℝ) (hgrowth : ∀ s > s₁, ∀ t : ℝ, ‖ζ (s, t)‖ ≤ C * Real.exp (δ₀ * s)) :
    ∃ μ : ℝ, μ ≤ δ₀ ∧ ∃ e : ℝ → CauchyRiemannIndex.Vec n, IsLoopEigen Sinf μ e ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => Real.exp (-(μ * p.1)) • ζ p - e p.2) := by
  sorry

end FiniteEnergyPlane
