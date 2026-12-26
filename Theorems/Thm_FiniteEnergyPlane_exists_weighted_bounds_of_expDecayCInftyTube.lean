import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Weighted bounds on a tube for a map that decays along the zero section. Let `Y` be smooth on `ℂ × ball 0 ρ` and suppose that in
the coordinates `ζ = e^{2π(s+it)}` the difference `Y(ζ, w) - M(t, w)`, with `M` smooth and `1`-periodic in `t`, decays exponentially in
`C^∞`, uniformly in `w`. If `‖Y(ζ, 0)‖ ≤ C₀ e^{lam s}` for large `s`, then for `lam < lam' < 0` and `ρ' < ρ` there is `C` with
`‖Y(ζ, w)‖ ≤ C ((1 + ‖ζ‖) ^ (lam' / 2π) + ‖w‖)` and
`‖Y(ζ, w) - Y(ζ', w')‖ ≤ C (((1 + ‖ζ‖) ^ (lam' / 2π) + (‖w‖ + ‖w'‖)) ‖ζ - ζ'‖ / (1 + ‖ζ‖) + ‖w - w'‖)` for
`‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2`, on `ℂ × closedBall 0 ρ'`. -/
theorem exists_weighted_bounds_of_expDecayCInftyTube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ b ρ' : ℝ) (hb : 0 < b) (hρ' : 0 < ρ') (hρ : ρ' < ρ)
    (Y : ℂ × ℂ → E) (hY : ContDiffOn ℝ ∞ Y (univ ×ˢ ball (0 : ℂ) ρ))
    (M : ℝ × ℂ → E) (hM : ContDiffOn ℝ ∞ M (univ ×ˢ ball (0 : ℂ) ρ))
    (hMper : ∀ (t : ℝ) (w : ℂ), M (t + 1, w) = M (t, w))
    (hdec : ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ => Y (cylInf q.1 q.2.1, q.2.2) - M (q.2.1, q.2.2)) ρ b)
    (lam lam' C₀ s₀ : ℝ) (hlam : lam < lam') (hlam' : lam' < 0)
    (h0 : ∀ s ≥ s₀, ∀ t : ℝ, ‖Y (cylInf s t, 0)‖ ≤ C₀ * Real.exp (lam * s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ w : ℂ, ‖w‖ ≤ ρ' → ‖Y (ζ, w)‖ ≤ C * ((1 + ‖ζ‖) ^ (lam' / (2 * π)) + ‖w‖)) ∧
      ∀ ζ w ζ' w' : ℂ, ‖w‖ ≤ ρ' → ‖w'‖ ≤ ρ' → ‖ζ - ζ'‖ ≤ (1 + ‖ζ‖) / 2 →
        ‖Y (ζ, w) - Y (ζ', w')‖ ≤
          C * (((1 + ‖ζ‖) ^ (lam' / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖ζ - ζ'‖ / (1 + ‖ζ‖)) + ‖w - w'‖) := by
  sorry

end FiniteEnergyPlane
