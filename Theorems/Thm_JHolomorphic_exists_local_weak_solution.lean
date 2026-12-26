import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric Filter Topology DbarRegularity
open scoped ContDiff ENNReal NNReal

/-- Wendl, Lemma 2.24 (p. 39): let `2 < p < ∞` and `A ∈ L^p(D, End_ℝ(ℂⁿ))` on the open unit disc
`D`. For every `u₀ ∈ ℂⁿ` and every sufficiently small `ε > 0` there is a continuous
`u ∈ W^{1,p}(D_ε)` with `u(0) = u₀` that solves `∂̄u + A u = 0` weakly on `D_ε`. -/
theorem exists_local_weak_solution (n : ℕ) (p : ℝ) (hp : 2 < p)
    (A : ℂ → EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n))
    (hA : MemLp A (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (u₀ : EuclideanSpace ℂ (Fin n)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ u : ℂ → EuclideanSpace ℂ (Fin n), ContinuousOn u (ball 0 ε) ∧
      u 0 = u₀ ∧ ∃ us ut : ℂ → EuclideanSpace ℂ (Fin n), HasWeakPartialsOn (ball 0 ε) u us ut ∧
        MemLp u (ENNReal.ofReal p) (volume.restrict (ball 0 ε)) ∧
        MemLp us (ENNReal.ofReal p) (volume.restrict (ball 0 ε)) ∧
        MemLp ut (ENNReal.ofReal p) (volume.restrict (ball 0 ε)) ∧
        ∀ᵐ z ∂(volume.restrict (ball 0 ε)), us z + Complex.I • ut z + A z (u z) = 0 := by
  sorry

end JHolomorphic
