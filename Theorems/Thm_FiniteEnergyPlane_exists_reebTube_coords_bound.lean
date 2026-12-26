import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Tube coordinates around a periodic Reeb orbit `P = (x, T)` on a strictly star-shaped level `S`,
with two-sided bounds. Let `w(s, t) ∈ S` (for `s > s₀`) be `1`-periodic in `t` with
`w(s, t) - x(εTt + c) → 0` in `C^∞`. Then for `s ≥ s₁` the map `w` is written as
`w = proj H (x(τ) + h)` with `h ∈ ξ_{x(τ)}`, where `τ(s, t + 1) = τ(s, t) + εT`, `h` is
`1`-periodic, `τ(s, t) - εTt - c → 0` and `h → 0` in `C^∞`; moreover
`‖w - x(τ)‖ ≤ K ‖h‖`, `‖w - x(εTt + c)‖ ≤ K (‖h‖ + |τ - εTt - c|)` and, conversely,
`‖h‖ + |τ - εTt - c| ≤ K ‖w - x(εTt + c)‖`. -/
theorem exists_reebTube_coords_bound {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (c : ℝ) (w : ℝ × ℝ → V n) (s₀ : ℝ)
    (hwS : ∀ s > s₀, ∀ t : ℝ, H (w (s, t)) = 1)
    (hwper : ∀ s t : ℝ, w (s, t + 1) = w (s, t))
    (hw : TendstoZeroCInfty (fun p : ℝ × ℝ => w p - P.x (ε * P.T * p.2 + c))) :
    ∃ (τ : ℝ × ℝ → ℝ) (h : ℝ × ℝ → V n) (s₁ K : ℝ),
      TendstoZeroCInfty (fun p : ℝ × ℝ => τ p - ε * P.T * p.2 - c) ∧ TendstoZeroCInfty h ∧
      ∀ s ≥ s₁, ∀ t : ℝ,
        τ (s, t + 1) = τ (s, t) + ε * P.T ∧ h (s, t + 1) = h (s, t) ∧
        IsInXi H (P.x (τ (s, t))) (h (s, t)) ∧ w (s, t) = proj H (P.x (τ (s, t)) + h (s, t)) ∧
        ‖w (s, t) - P.x (τ (s, t))‖ ≤ K * ‖h (s, t)‖ ∧
        ‖w (s, t) - P.x (ε * P.T * t + c)‖ ≤ K * (‖h (s, t)‖ + |τ (s, t) - ε * P.T * t - c|) ∧
        ‖h (s, t)‖ + |τ (s, t) - ε * P.T * t - c| ≤ K * ‖w (s, t) - P.x (ε * P.T * t + c)‖ := by
  sorry

end FiniteEnergyPlane
