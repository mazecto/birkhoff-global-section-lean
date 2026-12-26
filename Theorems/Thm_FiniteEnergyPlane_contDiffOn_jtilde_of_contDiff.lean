import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Smoothness of `J̃` for an arbitrary smooth field of endomorphisms. If `S = H⁻¹(1)` is strictly
star-shaped and `K : V n → (V n →L[ℝ] V n)` is smooth (no compatibility is assumed), then the
symplectization structure `Jtilde H K` is smooth on `V n \ {0}`. -/
theorem contDiffOn_jtilde_of_contDiff {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (K : V n → V n →L[ℝ] V n) (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (Jtilde H K) {y | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
