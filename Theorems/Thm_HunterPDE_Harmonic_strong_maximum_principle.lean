import Mathlib
import Definitions.Def_HunterPDE_Harmonic_Subharmonic

namespace HunterPDE.Harmonic

/-- Theorem 2.13 of Hunter, *Notes on PDEs* (revised 6/18/2014), p. 26 (strong maximum
principle): if `Ω ⊆ ℝⁿ` is a connected open set, `u ∈ C²(Ω)` is subharmonic (`Δu ≥ 0` in `Ω`) and
`u` attains a global maximum value in `Ω` (at some `x₀ ∈ Ω`), then `u` is constant in `Ω`. -/
theorem strong_maximum_principle {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : IsSubharmonicOn Ω u) (hmax : ∃ x₀ ∈ Ω, ∀ x ∈ Ω, u x ≤ u x₀) :
    ∃ c : ℝ, ∀ x ∈ Ω, u x = c := by sorry

end HunterPDE.Harmonic
