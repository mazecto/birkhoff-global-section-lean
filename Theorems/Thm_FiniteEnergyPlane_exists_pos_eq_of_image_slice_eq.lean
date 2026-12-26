import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric

/-- Let `Φ : ℝ × ℂ → E` be `C¹` on `(-ε, ε) × D̄` with injective derivative (within this set) at every point,
and injective on the slice `{0} × D̄`. Then for some `δ ∈ (0, ε]` the slices `Φ(τ, D̄)`, `|τ| < δ`, are pairwise
distinct. -/
theorem exists_pos_eq_of_image_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → E)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (hinj : Set.InjOn (fun z => Φ (0, z)) (closedBall 0 1)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ τ ∈ Set.Ioo (-δ) δ, ∀ τ' ∈ Set.Ioo (-δ) δ,
      (fun z => Φ (τ, z)) '' closedBall 0 1 = (fun z => Φ (τ', z)) '' closedBall 0 1 → τ = τ' := by
  sorry

end FiniteEnergyPlane
