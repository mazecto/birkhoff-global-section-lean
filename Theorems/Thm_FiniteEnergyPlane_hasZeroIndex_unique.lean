import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique

section


open Metric

namespace FiniteEnergyPlane

private theorem hasZeroIndex_unique_aux {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
    (hm : HasZeroIndex f z₀ m) : k = m := by
  obtain ⟨-, r, hr, -, hkw⟩ := hk
  obtain ⟨-, r', hr', -, hmw⟩ := hm
  have hρ : min r r' / 2 ∈ Set.Ioo 0 r :=
    ⟨by positivity, by linarith [min_le_left r r', lt_min hr hr']⟩
  have hρ' : min r r' / 2 ∈ Set.Ioo 0 r' :=
    ⟨by positivity, by linarith [min_le_right r r', lt_min hr hr']⟩
  exact hasLoopWind_unique (hkw _ hρ) (hmw _ hρ')

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
    (hm : HasZeroIndex f z₀ m) : k = m :=
  hasZeroIndex_unique_aux hk hm

end

namespace FiniteEnergyPlane

/-- The local index of an isolated zero of a function `ℂ → ℂ` is unique. -/
theorem hasZeroIndex_unique {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
    (hm : HasZeroIndex f z₀ m) : k = m := by
  first
  | exact _root_.solution hk hm
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
