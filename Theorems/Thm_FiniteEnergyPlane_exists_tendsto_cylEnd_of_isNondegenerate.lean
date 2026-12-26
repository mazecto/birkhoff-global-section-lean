import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be a finite-energy `J̃`-holomorphic curve on `D \ {0}`, `P = (x, T)` a nondegenerate
periodic Reeb orbit and `σ = ±1`. In the cylindrical coordinates `cylEnd` at `0`, suppose every
derivative of order `≥ 1` of `a(s, t) - σ T s` tends to `0` uniformly in `t`, and that for every
`m` and `ε > 0`, for all large `s` there is a phase `c'` such that the derivatives of order `≤ m`
of `w - x(σ T t + c')` at `(s, t)` are at most `ε` for all `t`. Then there are constants `d, c`
with `a(s, t) - σ T s - d → 0` and `w(s, t) - x(σ T t + c) → 0` uniformly in `t`. -/
theorem exists_tendsto_cylEnd_of_isNondegenerate {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hA : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => endA H u cylEnd p - σ * P.T * p.1) (s, t)‖ ≤ ε)
    (hW : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c' : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j
        (fun p : ℝ × ℝ => endW H u cylEnd p - P.x (σ * P.T * p.2 + c')) (s, t)‖ ≤ ε) :
    ∃ d c : ℝ,
      TendstoZeroUnif (fun p : ℝ × ℝ => endA H u cylEnd p - σ * P.T * p.1 - d) ∧
        TendstoZeroUnif (fun p : ℝ × ℝ => endW H u cylEnd p - P.x (σ * P.T * p.2 + c)) := by
  sorry

end FiniteEnergyPlane
