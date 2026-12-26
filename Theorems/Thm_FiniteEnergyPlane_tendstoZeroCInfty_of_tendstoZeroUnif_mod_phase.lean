import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P = (x, T)` be a periodic Reeb orbit, `σ = ±1`, and `A : ℝ × ℝ → ℝ`, `W : ℝ × ℝ → V n`
smooth on some `(s₀, ∞) × ℝ`. Suppose every derivative of order `≥ 1` of `A(s, t) - σ T s` tends to
`0` uniformly in `t`; for every `m` and `ε > 0`, for all large `s` there is a phase `c'` such that
the derivatives of order `≤ m` of `W - x(σ T t + c')` at `(s, t)` are at most `ε` for all `t`; and
`A(s, t) - σ T s - d → 0`, `W(s, t) - x(σ T t + c) → 0` uniformly in `t`. Then both
`A(s, t) - σ T s - d` and `W(s, t) - x(σ T t + c)` tend to `0` in `C^∞`. -/
theorem tendstoZeroCInfty_of_tendstoZeroUnif_mod_phase {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (A : ℝ × ℝ → ℝ) (W : ℝ × ℝ → V n)
    (hsm : ∃ s₀ : ℝ, ContDiffOn ℝ ∞ A (Set.Ioi s₀ ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ W (Set.Ioi s₀ ×ˢ Set.univ))
    (hA : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => A p - σ * P.T * p.1) (s, t)‖ ≤ ε)
    (hW : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c' : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => W p - P.x (σ * P.T * p.2 + c')) (s, t)‖ ≤ ε)
    (d c : ℝ) (hA0 : TendstoZeroUnif (fun p : ℝ × ℝ => A p - σ * P.T * p.1 - d))
    (hW0 : TendstoZeroUnif (fun p : ℝ × ℝ => W p - P.x (σ * P.T * p.2 + c))) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => A p - σ * P.T * p.1 - d) ∧
      TendstoZeroCInfty (fun p : ℝ × ℝ => W p - P.x (σ * P.T * p.2 + c)) := by
  sorry

end FiniteEnergyPlane
