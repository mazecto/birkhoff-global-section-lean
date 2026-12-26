import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem global_conjugacy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A P : E →L[ℝ] E) (τ : ℝ) (hτ : 0 < τ)
    (hPP : ∀ v, P (P v) = P v) (hPA : ∀ v, P (A v) = A (P v))
    (hs : ∀ v, ‖NormedSpace.exp (τ • A) (P v)‖ ≤ ‖v‖ / 4)
    (hu : ∀ v, ‖NormedSpace.exp ((-τ) • A) (v - P v)‖ ≤ ‖v‖ / 4) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ (g : E → E) (ε M : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
      (∀ x y, ‖g x - g y‖ ≤ ε * ‖x - y‖) → (∀ x, ‖g x‖ ≤ M) →
      ∀ ψ : ℝ → E → E, (∀ x, ψ 0 x = x) →
        (∀ x t, HasDerivAt (fun s => ψ s x) (A (ψ t x) + g (ψ t x)) t) →
        ∃ H : E ≃ₜ E, (∀ x, ‖H x - x‖ ≤ C * M) ∧ ∀ t x, H (NormedSpace.exp (t • A) x) = ψ t (H x) := by sorry

end TeschlODE.LocalBehavior.HG
