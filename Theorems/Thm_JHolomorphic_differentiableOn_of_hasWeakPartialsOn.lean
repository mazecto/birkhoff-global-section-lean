import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Complex.Conformal

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal

/-- Let `p > 2` and `U ⊆ ℂ` open. A map `f : U → ℂⁿ` that is continuous on `U`, has weak partial
derivatives `fₛ`, `fₜ` on `U` with `f, fₛ, fₜ ∈ L^p(K)` for every compact `K ⊆ U`, and satisfies
`fₛ + i fₜ = 0` almost everywhere on `U`, is holomorphic on `U`. -/
theorem differentiableOn_of_hasWeakPartialsOn (n : ℕ) (p : ℝ) (hp : 2 < p) {U : Set ℂ}
    (hU : IsOpen U) (f fs ft : ℂ → EuclideanSpace ℂ (Fin n)) (hf : ContinuousOn f U)
    (hw : HasWeakPartialsOn U f fs ft)
    (hLp : ∀ K ⊆ U, IsCompact K →
      MemLp f (ENNReal.ofReal p) (volume.restrict K) ∧
      MemLp fs (ENNReal.ofReal p) (volume.restrict K) ∧
      MemLp ft (ENNReal.ofReal p) (volume.restrict K))
    (heq : ∀ᵐ z ∂(volume.restrict U), fs z + Complex.I • ft z = 0) :
    DifferentiableOn ℂ f U := by
  sorry

end JHolomorphic
