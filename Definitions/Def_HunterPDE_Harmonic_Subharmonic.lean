import Mathlib

open Laplacian

namespace HunterPDE.Harmonic

/-- Definition 2.4 of Hunter, *Notes on PDEs*, p. 22: on an open set `Ω ⊆ ℝⁿ`, a function
`u ∈ C²(Ω)` is subharmonic if `Δu ≥ 0` in `Ω`. -/
def IsSubharmonicOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, 0 ≤ Δ u x

/-- Definition 2.4 of Hunter, *Notes on PDEs*, p. 22: on an open set `Ω ⊆ ℝⁿ`, a function
`u ∈ C²(Ω)` is superharmonic if `Δu ≤ 0` in `Ω`. -/
def IsSuperharmonicOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, Δ u x ≤ 0

end HunterPDE.Harmonic
