import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology

/-- A `J`-holomorphic map stays `J`-holomorphic under a real rescaling and translation of the
domain: if `u` is `J`-holomorphic on `U ⊆ ℂ`, then `ζ ↦ u (a + c ζ)` (`a ∈ ℂ`, `c ∈ ℝ`) is
`J`-holomorphic on the preimage `{ζ | a + c ζ ∈ U}`. -/
theorem isJHolomorphicOn_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (u : ℂ → E) (hu : IsJHolomorphicOn J U u)
    (a : ℂ) (c : ℝ) :
    IsJHolomorphicOn J {ζ | a + (c : ℂ) * ζ ∈ U} (fun ζ => u (a + (c : ℂ) * ζ)) := by
  sorry

end JHolomorphic
