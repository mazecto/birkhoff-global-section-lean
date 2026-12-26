import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `x` be a smooth `1`-periodic loop in `ℝ⁴` and `M(t) : ℂ → ℝ⁴` a smooth `1`-periodic family of
real-linear maps such that `x(t)`, `x'(t)` and `M(t)` are linearly independent
(`p x + q x' + M β = 0` only for `p = q = 0`, `β = 0`). Let `α(s, t)`, `W(s, t) - x(t)` and
`L(s, t) - M(t)` decay like `e^{-bs}` in `C^∞`, and put
`F(s, t, β) = e^{2(d - Ts)} (e^{2α(s, t)} W(s, t) + L(s, t) β)`. Then for some `c > 0` and some smooth
`Ψ₀(t, β)`, `1`-periodic in `t`: the map `(s, t, β) ↦ (-Ts, 0) + Ψ₀(t, β)` has injective derivative for
`|β| ≤ c`; `symplCoord H ∘ F` minus this map tends to `0` in `C^∞` as `s → ∞`, uniformly in `t` and
`|β| < c`; and for large `s` and `|β| < c`, `F ≠ 0` (stated for the second factor) and `DF` is
injective. -/
theorem exists_symplCoord_model_of_expDecay (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (x : ℝ → V 1) (hx : ContDiff ℝ ∞ x)
    (hxp : Function.Periodic x 1) (M : ℝ → ℂ →L[ℝ] V 1) (hM : ContDiff ℝ ∞ M)
    (hMp : Function.Periodic M 1)
    (hind : ∀ (t p q : ℝ) (β : ℂ), p • x t + q • deriv x t + M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0)
    (α : ℝ × ℝ → ℝ) (W : ℝ × ℝ → V 1) (L : ℝ × ℝ → ℂ →L[ℝ] V 1)
    (hα : ExpDecayCInfty α b) (hW : ExpDecayCInfty (fun p : ℝ × ℝ => W p - x p.2) b)
    (hL : ExpDecayCInfty (fun p : ℝ × ℝ => L p - M p.2) b) :
    ∃ (c : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < c ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ β : ℂ, Ψ₀ (t + 1, β) = Ψ₀ (t, β)) ∧
      (∀ t : ℝ, ∀ β ∈ closedBall (0 : ℂ) c,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, β))) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Real.exp (2 * (d - T * q.1)) •
            (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, β)‖ < ε) ∧
      ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        Real.exp (2 * α (s, t)) • W (s, t) + L (s, t) β ≠ 0 ∧
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ => Real.exp (2 * (d - T * q.1)) •
          (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) (s, t, β)) := by
  sorry

end FiniteEnergyPlane
