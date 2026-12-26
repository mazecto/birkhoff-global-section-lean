import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `P = (x, T)` be a nondegenerate periodic Reeb orbit on a strictly star-shaped level. There are
`θ, C > 0` such that every `C¹`, `1`-periodic loop `γ` in `S` that is `θ`-close in `C¹` to `t ↦ x(Tt + c)` for some
`c` satisfies `|∫₀¹ λ(γ') - T| ≤ C ∫₀¹ ‖π γ'‖²`, where `π v = v - λ(v) R` is the projection onto `ξ`. -/
theorem exists_abs_integral_liouville_sub_period_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (γ γ' : ℝ → V n) (c : ℝ),
      (∀ t, HasDerivAt γ (γ' t) t) → Continuous γ' → Function.Periodic γ 1 →
      (∀ t, H (γ t) = 1) →
      (∀ t, ‖γ t - P.x (P.T * t + c)‖ ≤ θ ∧
        ‖γ' t - P.T • reeb H (P.x (P.T * t + c))‖ ≤ θ) →
      |(∫ t in (0:ℝ)..1, liouville (γ t) (γ' t)) - P.T| ≤
        C * ∫ t in (0:ℝ)..1, ‖piXi H (γ t) (γ' t)‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
