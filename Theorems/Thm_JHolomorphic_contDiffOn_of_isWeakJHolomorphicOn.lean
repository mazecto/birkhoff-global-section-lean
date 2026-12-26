import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

/-- Wendl, Theorem 2.22 (1) (p. 35), case `k = 1`: let `p > 2` and let `J` be a smooth almost
complex structure on an open set `O ⊆ E`. A map `u ∈ W^{1,p}_loc(U)` on an open set `U ⊆ ℂ`,
continuous with values in `O`, that satisfies `∂ₛu + J(u) ∂ₜu = 0` almost everywhere, is `C^∞` on
`U`. (Wendl works on the disc with `E = ℂⁿ`, `O = ℂⁿ`, `J(0) = i` and `u(0) = 0`.) -/
theorem contDiffOn_of_isWeakJHolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → E) (hu : IsWeakJHolomorphicOn p J O U u) :
    ContDiffOn ℝ ∞ u U := by
  sorry

end JHolomorphic
