import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem global_flow_of_lipschitz {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : NNReal)
    (hF : LipschitzWith K F) :
    ∃ ψ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), (∀ x, ψ 0 x = x) ∧
      ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t := by sorry

end TeschlODE.LocalBehavior.HG
