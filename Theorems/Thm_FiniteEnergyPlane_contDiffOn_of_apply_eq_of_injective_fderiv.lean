import Mathlib

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `F : ℝ × ℂ → E` (with `E` finite-dimensional) and `g : ℝ → E` be `C^l` (`l ≥ 1`) on
`S × ℂ` and `S`, for an open set `S ⊆ ℝ`. If `ρ : ℝ → ℂ` is continuous on `S`, satisfies
`F (t, ρ t) = g t` on `S`, and the derivative of `w ↦ F (t, w)` at `ρ t` is injective for every
`t ∈ S`, then `ρ` is `C^l` on `S`. -/
theorem contDiffOn_of_apply_eq_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : ℕ} (hl : 1 ≤ l) {S : Set ℝ} (hS : IsOpen S)
    {F : ℝ × ℂ → E} {g : ℝ → E} {ρ : ℝ → ℂ}
    (hF : ContDiffOn ℝ l F (S ×ˢ Set.univ)) (hg : ContDiffOn ℝ l g S) (hρ : ContinuousOn ρ S)
    (heq : ∀ t ∈ S, F (t, ρ t) = g t)
    (hinj : ∀ t ∈ S, Function.Injective (fderiv ℝ (fun w => F (t, w)) (ρ t))) :
    ContDiffOn ℝ l ρ S := by
  sorry

end FiniteEnergyPlane
