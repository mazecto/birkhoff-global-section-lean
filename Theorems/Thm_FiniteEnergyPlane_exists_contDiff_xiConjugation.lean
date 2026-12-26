import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- For a compatible complex structure `J₀` on the contact planes `ξ` of a strictly star-shaped level
`S ⊂ ℝ⁴` there are a smooth field `K` of linear maps and a smooth vector field `e` such that, at every
`x ∈ S`, `e x` is a nonzero vector of `ξ_x` fixed by `K x`, and `K x` restricts to an involution of
`ξ_x` that anticommutes with `J₀ x` and is skew for `ω₀`. -/
theorem exists_contDiff_xiConjugation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (K : V 1 → V 1 →L[ℝ] V 1) (e : V 1 → V 1), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ e ∧
      ∀ x ∈ energySurface H, IsInXi H x (e x) ∧ e x ≠ 0 ∧ K x (e x) = e x ∧
        ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
            omega0 (K x v) w = -omega0 v (K x w) := by
  sorry

end FiniteEnergyPlane
