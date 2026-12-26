import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `P = (x, T)` be a nondegenerate periodic Reeb orbit, `μ > 0` and `K` real. There is `K'` such that for every
`κ > 0` there is `η > 0` with the following property. Let `v, v₀` be smooth maps `(s₀, ∞) × ℝ → ℝ × S`, `1`-periodic
in `t`, with `‖∂ₛg - (-T, 0)‖, ‖∂ₜg - (0, -T R(w_g))‖ ≤ K e^{-μ(s - s₀)}` for `g = v, v₀`. If
`v₀ - (-Ts + d₀, x(-Tt + c₀)) → 0` uniformly and `v, v₀` are `η`-close, then for some shift `c` with `‖c‖ < κ`, `v` and
`v₀(· + c)` and their first derivatives differ by at most `K' e^{-μ(s - s₀)}` for `s ≥ s₀ + 1`. -/
theorem exists_shift_expClose_of_expDecay_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (K μ : ℝ)
    (hμ : 0 < μ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧
      ∀ (s₀ d₀ c₀ : ℝ) (v v₀ : ℝ × ℝ → ℝ × V n),
      (∀ g ∈ ({v, v₀} : Set (ℝ × ℝ → ℝ × V n)), ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ univ) ∧
        ∀ s > s₀, ∀ t : ℝ, g (s, t + 1) = g (s, t) ∧ H (g (s, t)).2 = 1 ∧
          ‖fderiv ℝ g (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
          ‖fderiv ℝ g (s, t) (0, 1) - (0, (-P.T) • reeb H (g (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - s₀)))) →
      TendstoZeroUnif (fun q : ℝ × ℝ => v₀ q - (-P.T * q.1 + d₀, P.x (-P.T * q.2 + c₀))) →
      (∀ s > s₀, ∀ t : ℝ, dist (v (s, t)) (v₀ (s, t)) ≤ η) →
      ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, s₀ + 1 ≤ q.1 →
        dist (v q) (v₀ (q + c)) ≤ K' * Real.exp (-(μ * (q.1 - s₀))) ∧
          ‖fderiv ℝ v q - fderiv ℝ (fun q' => v₀ (q' + c)) q‖ ≤
            K' * Real.exp (-(μ * (q.1 - s₀))) := by
  sorry

end FiniteEnergyPlane
