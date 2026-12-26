import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Any two compatible complex structures on `ξ` over a strictly star-shaped level are joined by a jointly smooth
one-parameter family of compatible structures. The endpoints agree with the given structures on `ξ` over the level. -/
theorem exists_contDiff_family_isCompatibleXiStructure (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ J₁ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (hJ₁ : IsCompatibleXiStructure H J₁) :
    ∃ J : ℝ → V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ (fun q : ℝ × V 1 => J q.1 q.2) ∧
      (∀ s, IsCompatibleXiStructure H (J s)) ∧
      ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J 0 x v = J₀ x v ∧ J 1 x v = J₁ x v := by
  sorry

end FiniteEnergyPlane
