import Mathlib
import Definitions.Def_TeschlODE_LocalBehavior_eigenvalues
import Definitions.Def_TeschlODE_Shared_IsMaximalFlow

namespace TeschlODE.LocalBehavior

/-- Teschl, Theorem 9.9 (Hartman–Grobman), p. 264. `f` is a C¹ vector field on the open set
`M ⊆ ℝⁿ` (the book's "differentiable"; its proof uses continuity of `∂f/∂x`) with the hyperbolic
fixed point `0`: `f 0 = 0` and no eigenvalue of the Jacobian matrix `A = df₀` has zero real part.
`Φ` is the (local) flow of `ẋ = f(x)` with maximal intervals `I x`. Then there is a homeomorphism
`ϕ = id + h` of `ℝⁿ` with `h` bounded such that `ϕ ∘ e^{tA} = Φ_t ∘ ϕ` (9.34) in a sufficiently
small neighborhood of `0`, read as: there is a neighborhood `U` of `0` such that for all `x`, `t`
with `e^{sA} x ∈ U` for every `s` between `0` and `t`, the time `t` lies in the maximal interval
of `ϕ x` and `ϕ (e^{tA} x) = Φ(t, ϕ x)`. -/
theorem hartman_grobman {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsOpen M)
    (h0M : (0 : Fin n → ℝ) ∈ M) (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiffOn ℝ 1 f M)
    (hf0 : f 0 = 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = LinearMap.toMatrix' (fderiv ℝ f 0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (hhyp : ∀ z ∈ eigenvalues A, z.re ≠ 0)
    (I : (Fin n → ℝ) → Set ℝ) (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hΦ : TeschlODE.Shared.IsMaximalFlow f M I Φ) :
    ∃ ϕ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∃ C : ℝ, ∀ x, ‖ϕ x - x‖ ≤ C) ∧
      ∃ U ∈ nhds (0 : Fin n → ℝ), ∀ (x : Fin n → ℝ) (t : ℝ),
        (∀ s ∈ Set.uIcc 0 t, (NormedSpace.exp (s • A)).mulVec x ∈ U) →
          t ∈ I (ϕ x) ∧ ϕ ((NormedSpace.exp (t • A)).mulVec x) = Φ t (ϕ x) := by sorry

end TeschlODE.LocalBehavior
