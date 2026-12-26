import Mathlib
import Definitions.Def_TeschlODE_IVP_IsSolutionOn

namespace TeschlODE.IVP

theorem global_existence_linear_growth {n : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : Continuous f)
    (hgrowth : ∀ T : ℝ, 0 < T → ∃ M L : ℝ, ∀ t ∈ Set.Icc (-T) T,
      ∀ x : EuclideanSpace ℝ (Fin n), ‖f (t, x)‖ ≤ M + L * ‖x‖)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (I : Set ℝ) (hIo : IsOpen I) (hIc : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (hφ : IsSolutionOn Set.univ f I φ) (hφ₀ : φ t₀ = x₀) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n), IsSolutionOn Set.univ f Set.univ ψ ∧
      Set.EqOn ψ φ I := by sorry

end TeschlODE.IVP
