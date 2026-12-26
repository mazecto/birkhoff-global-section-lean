import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- Hryniewicz (2014), § 2.2: the symplectization structure `J̃` built from any field `J` of
endomorphisms is invariant under the radial scaling `y ↦ c y`, `c > 0` (the `ℝ`-action on
`ℝ × S`); no compatibility of `J` is assumed. -/
theorem jtilde_smul_of_pos {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (y : V n) {c : ℝ} (hc : 0 < c) :
    Jtilde H J (c • y) = Jtilde H J y := by
  sorry

end FiniteEnergyPlane
