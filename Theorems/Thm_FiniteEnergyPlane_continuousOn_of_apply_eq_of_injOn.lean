import Mathlib

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `K ⊆ ℂ` be compact, `F : ℝ × ℂ → E` continuous on `S × K` and `g : ℝ → E` continuous on
`S` (`E` Hausdorff). If `ρ : ℝ → ℂ` takes values in `K` on `S`, satisfies `F (t, ρ t) = g t`, and
every `w ↦ F (t, w)` (`t ∈ S`) is injective on `K`, then `ρ` is continuous on `S`. -/
theorem continuousOn_of_apply_eq_of_injOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set ℝ} {K : Set ℂ} (hK : IsCompact K) {F : ℝ × ℂ → E} {g : ℝ → E} {ρ : ℝ → ℂ}
    (hF : ContinuousOn F (S ×ˢ K)) (hg : ContinuousOn g S) (hρK : ∀ t ∈ S, ρ t ∈ K)
    (heq : ∀ t ∈ S, F (t, ρ t) = g t) (hinj : ∀ t ∈ S, Set.InjOn (fun w => F (t, w)) K) :
    ContinuousOn ρ S := by
  sorry

end FiniteEnergyPlane
