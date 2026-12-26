import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology

private theorem tendsto_of_tendsto_comp_of_injOn_isCompact_aux {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K → Y := fun x => f x
  have hg : Continuous g := hf.restrict
  have hginj : Function.Injective g := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
  have hemb := (hg.isClosedEmbedding hginj).isEmbedding
  let w' : α → K := fun a => ⟨w a, hw a⟩
  have h' : Tendsto w' l (𝓝 ⟨z, hz⟩) := by
    rw [hemb.tendsto_nhds_iff]
    exact h
  exact (continuous_subtype_val.tendsto _).comp h'

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology

private theorem solution {α X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : Set.InjOn f K) {l : Filter α} {w : α → X}
    (hw : ∀ a, w a ∈ K) {z : X} (hz : z ∈ K) (h : Tendsto (fun a => f (w a)) l (𝓝 (f z))) :
    Tendsto w l (𝓝 z) :=
  tendsto_of_tendsto_comp_of_injOn_isCompact_aux hK hf hinj hw hz h

end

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
  first
  | exact _root_.solution hK hf hinj hw hz h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
