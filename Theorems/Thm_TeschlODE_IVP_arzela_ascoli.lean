import Mathlib

namespace TeschlODE.IVP

theorem arzela_ascoli {n : ℕ} (a b : ℝ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ∀ m : ℕ, ContinuousOn (x m) (Set.Icc a b))
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      |t - s| < δ → ‖x m t - x m s‖ ≤ ε)
    (hbdd : ∃ R : ℝ, ∀ m : ℕ, ∀ t ∈ Set.Icc a b, ‖x m t‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ → EuclideanSpace ℝ (Fin n),
      TendstoUniformlyOn (fun k => x (φ k)) y Filter.atTop (Set.Icc a b) := by sorry

end TeschlODE.IVP
