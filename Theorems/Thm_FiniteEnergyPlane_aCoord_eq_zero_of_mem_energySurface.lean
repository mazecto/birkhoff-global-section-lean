import Definitions.Def_FiniteEnergyPlane_Setting

section




namespace FiniteEnergyPlane

private theorem aCoord_eq_zero_of_mem_energySurface_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 x hx0
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨r, hr0, hr1⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos e1]
    have := hru _ (Classical.choose_spec e1)
    have h1' := hru 1 ⟨one_pos, by rw [one_smul]; exact hx⟩
    rw [this, h1']
  unfold aCoord; rw [h1, Real.log_one]; simp

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 :=
  aCoord_eq_zero_of_mem_energySurface_aux H hH x hx

end

namespace FiniteEnergyPlane

/-- On a strictly star-shaped level `S = H⁻¹(1)` the `ℝ`-coordinate of the symplectization vanishes:
`aCoord H x = 0` for every `x` with `H x = 1`. -/
theorem aCoord_eq_zero_of_mem_energySurface {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  first
  | exact _root_.solution H hH x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
