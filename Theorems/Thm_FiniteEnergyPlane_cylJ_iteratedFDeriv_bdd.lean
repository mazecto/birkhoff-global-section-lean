import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Under a standard tube structure, every derivative of `(s, t, w) ↦ cylJ Jbar s t w` is bounded
on `[s₁, ∞) × ℝ × closedBall 0 (ρ/2)` for some `s₁`. -/
theorem cylJ_iteratedFDeriv_bdd (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf) (m : ℕ) :
    ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ w ∈ closedBall (0 : ℂ) (ρ / 2),
      ‖iteratedFDeriv ℝ m (fun q : ℝ × ℝ × ℂ => cylJ Jbar q.1 q.2.1 q.2.2) (s, t, w)‖ ≤ C := by
  sorry

end FiniteEnergyPlane
