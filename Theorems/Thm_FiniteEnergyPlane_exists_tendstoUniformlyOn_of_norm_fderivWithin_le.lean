import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Let `s` be a convex set with nonempty interior in a real normed space `X`, and `W` a real Banach space.
Let `a ν : X → W` have derivatives `a' ν x` within `s` at every `x ∈ s`, bounded on every compact subset of `s`
uniformly in `ν`. If `(a ν)` is uniformly Cauchy on every compact subset of the interior of `s`, then it converges
uniformly on every compact subset of `s` to some `b : X → W`. -/
theorem exists_tendstoUniformlyOn_of_norm_fderivWithin_le {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {s : Set X}
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (a : ℕ → X → W) (a' : ℕ → X → X →L[ℝ] W)
    (ha : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (a ν) (a' ν x) s x)
    (hM : ∀ K ⊆ s, IsCompact K → ∃ M : ℝ, ∀ ν, ∀ x ∈ K, ‖a' ν x‖ ≤ M)
    (hint : ∀ K ⊆ interior s, IsCompact K → UniformCauchySeqOn a atTop K) :
    ∃ b : X → W, ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn a b atTop K := by
  sorry

end FiniteEnergyPlane
