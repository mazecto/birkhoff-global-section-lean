import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A graph chart from a transverse frame. Let `S = H⁻¹(1) ⊂ ℝ⁴` be strictly star-shaped, `e : ℂ → ℝ⁴`
smooth, `Γ₀` a finite subset of the open unit disk, and `u₀` a smooth nowhere zero map on the closed unit
disk minus `Γ₀`. Let `N z : ℂ →L[ℝ] ℝ⁴` be a smooth family there, with `Du₀(z) a + N z b = 0` only for
`a = b = 0`. Let `c, v` be smooth `1`-periodic loops in `ℂ` with `c t ∈ B_ρ`, `u₀(e^{2πit}) = e(c t)` and
`N(e^{2πit}) 1 = De(c t)(v t)`. At each `w ∈ Γ₀`, in the coordinates `z = w + e^{-2π(s+it)}`, assume
that for some periodic Reeb orbit `(Q, T)`, some `d, c₁`, `b > 0` and a smooth `1`-periodic `M`, the
quantities `aCoord (u₀) + Ts - d`, `proj (u₀) - Q(-Tt + c₁)` and `e^{-2(d - Ts)} N - M(t)` decay like
`e^{-bs}` in `C^∞`, and that `x`, `R(x)`, `M(t)` are linearly independent at `x = Q(-Tt + c₁)`. Then
there is a graph chart of some width around `(Γ₀, u₀)`. Moreover the fibres over real `b` on the unit circle
lift continuously to the parameter disk: `Φ (e^{2πit}, b) = e (g (t, b))` for `|b| < c`, with `g` continuous
and values in `B_ρ`. -/
theorem exists_isGraphChart_lift_of_normalFrame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (ρ : ℝ) (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (u₀ : ℂ → V 1) (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hu0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), u₀ z ≠ 0)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hNinj : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
      fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0)
    (c v : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hcp : Function.Periodic c 1)
    (hvp : Function.Periodic v 1)
    (hcv : ∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
      N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t))
    (hend : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
      ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
      ExpDecayCInfty (fun p : ℝ × ℝ =>
        Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
      ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
        M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  sorry

end FiniteEnergyPlane
