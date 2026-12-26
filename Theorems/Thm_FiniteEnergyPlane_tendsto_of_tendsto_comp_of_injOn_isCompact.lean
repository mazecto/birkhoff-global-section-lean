import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

namespace FiniteEnergyPlane

open Filter Topology

/-- Convergence in the image of a compact set under a continuous injective map lifts back: if `f`
is continuous and injective on a compact set `K` with Hausdorff target, `w` takes values in `K`,
`z ∈ K`, and `f ∘ w → f z` along a filter, then `w → z` along that filter. -/
theorem tendsto_of_tendsto_comp_of_injOn_isCompact {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) := by
  sorry

end FiniteEnergyPlane
