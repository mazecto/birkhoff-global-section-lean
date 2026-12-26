import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace ContDiff

/-- Successive conditions on smooth functions that vanish off a compact set `B` and vanish to first order
on a set `F`. Let `Q n`, `U n` be conditions on functions such that every `h` with `Q n h` is of this kind,
`U n` holds for all functions vanishing off `B` that are close to such an `h` in some `C^N` norm, and every
`h` with `Q n h` has `C^N`-close functions satisfying `Q (n + 1)`, for every `N`. Then near every `h₀` with
`Q 0 h₀`, in any `C^N` norm, there is a function of this kind satisfying all conditions `U n`. -/
theorem exists_forall_of_perturbation_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B F : Set E} (hB : IsCompact B) (Q U : ℕ → (E → ℝ) → Prop)
    (hQ : ∀ n h, Q n h → ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      ∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0)
    (hopen : ∀ n h, Q n h → ∃ δ > 0, ∃ N : ℕ, ∀ h' : E → ℝ, ContDiff ℝ ∞ h' →
      (∀ y ∉ B, h' y = 0) →
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ) → U n h')
    (hstep : ∀ n h, Q n h → ∀ δ > 0, ∀ N : ℕ, ∃ h', Q (n + 1) h' ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ)
    {h₀ : E → ℝ} (h0 : Q 0 h₀) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      (∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0) ∧ (∀ n, U n h) ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h z - h₀ z) y‖ ≤ δ := by sorry

end ContDiff
