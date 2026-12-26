import Mathlib

namespace FiniteEnergyPlane

open Metric Set

/-- Let `Θ` and `b` be continuous on `B` and jointly injective there. Consider a continuous family of closed curves `C τ` in `B`, `|τ| < ε`, pairwise disjoint,
on each of which `Θ` takes every value on the unit circle and determines the point. For some `τ`, the curve `C τ` lies strictly above
`C 0`: at points with the same value of `Θ` on the unit circle, `b` is larger on `C τ`. -/
theorem exists_outward_of_disjoint_graphs (ε : ℝ) (hε : 0 < ε) (C : ℝ → ℝ → ℂ)
    (hC : ContinuousOn (fun q : ℝ × ℝ => C q.1 q.2) (Ioo (-ε) ε ×ˢ univ))
    (B : Set ℂ) (hCB : ∀ τ ∈ Ioo (-ε) ε, ∀ s, C τ s ∈ B) (Θ : ℂ → ℂ) (b : ℂ → ℝ) (hΘ : ContinuousOn Θ B)
    (hb : ContinuousOn b B) (hΘb : ∀ z ∈ B, ∀ z' ∈ B, Θ z = Θ z' → b z = b z' → z = z')
    (hsurj : ∀ τ ∈ Ioo (-ε) ε, ∀ θ : ℂ, ‖θ‖ = 1 → ∃ s ∈ Icc (0 : ℝ) 1, Θ (C τ s) = θ)
    (hinj : ∀ τ ∈ Ioo (-ε) ε, ∀ s s', Θ (C τ s) = Θ (C τ s') → C τ s = C τ s')
    (hdisj : ∀ τ ∈ Ioo (-ε) ε, ∀ τ' ∈ Ioo (-ε) ε, ∀ s s', C τ s = C τ' s' → τ = τ') :
    ∃ τ ∈ Ioo (-ε) ε, ∀ s s', ‖Θ (C τ s)‖ = 1 → Θ (C τ s) = Θ (C 0 s') → b (C 0 s') < b (C τ s) := by
  sorry

end FiniteEnergyPlane
