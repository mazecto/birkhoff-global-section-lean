import Mathlib

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Let `Γ` be a finite subset of the open unit disk and `f` a map into a real Banach space that is
smooth on the closed unit disk minus `Γ`. Then some `g`, smooth on `ℂ \ Γ`, agrees with `f` on the
closed unit disk minus `Γ`. -/
theorem exists_contDiffOn_compl_eqOn_closedBall_diff {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1 \ (Γ : Set ℂ))) :
    ∃ g : ℂ → F, ContDiffOn ℝ ∞ g (Γ : Set ℂ)ᶜ ∧ EqOn g f (closedBall 0 1 \ (Γ : Set ℂ)) := by
  sorry

end FiniteEnergyPlane
