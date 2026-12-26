import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique

open Metric

namespace FiniteEnergyPlane

theorem hasZeroIndex_unique_aux {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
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

theorem solution {f : ℂ → ℂ} {z₀ : ℂ} {k m : ℤ} (hk : HasZeroIndex f z₀ k)
    (hm : HasZeroIndex f z₀ m) : k = m :=
  hasZeroIndex_unique_aux hk hm
