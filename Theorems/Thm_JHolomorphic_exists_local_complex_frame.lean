import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `E` have real dimension `2n` and let `J̄ : ℂ → End_ℝ(E)` be smooth on the open unit disc with
`J̄(z)² = -1`. Then for some `0 < ρ ≤ 1` there are smooth maps `Ψ : D_ρ → Hom_ℝ(ℂⁿ, E)` and
`Ψ⁻¹ : D_ρ → Hom_ℝ(E, ℂⁿ)`, inverse to each other at every point, with `Ψ(z)(i w) = J̄(z) Ψ(z) w`. -/
theorem exists_local_complex_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (hn : Module.finrank ℝ E = 2 * n) (Jbar : ℂ → E →L[ℝ] E)
    (hJbar : ContDiffOn ℝ ∞ Jbar (ball 0 1))
    (hJbar2 : ∀ z ∈ ball (0 : ℂ) 1, (Jbar z).comp (Jbar z) = -ContinuousLinearMap.id ℝ E) :
    ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∃ Ψ : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] E,
      ∃ Ψi : ℂ → E →L[ℝ] EuclideanSpace ℂ (Fin n),
        ContDiffOn ℝ ∞ Ψ (ball 0 ρ) ∧ ContDiffOn ℝ ∞ Ψi (ball 0 ρ) ∧
        ∀ z ∈ ball (0 : ℂ) ρ, (∀ v, Ψi z (Ψ z v) = v) ∧ (∀ x, Ψ z (Ψi z x) = x) ∧
          ∀ w, Ψ z (Complex.I • w) = Jbar z (Ψ z w) := by
  sorry

end JHolomorphic
