import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

namespace CauchyRiemannIndex

/-- For a continuous map `f` on a compact pseudometric space and an open set `U` of pairs that
contains every diagonal pair `(f x, f x)`, there is a `δ > 0` such that `(f x, f y) ∈ U` whenever
`dist x y < δ`. -/
theorem exists_pos_forall_dist_lt_pair_mem {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] (f : X → Y) (hf : Continuous f) (U : Set (Y × Y)) (hU : IsOpen U)
    (hfU : ∀ x, (f x, f x) ∈ U) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → (f x, f y) ∈ U := by sorry

end CauchyRiemannIndex
