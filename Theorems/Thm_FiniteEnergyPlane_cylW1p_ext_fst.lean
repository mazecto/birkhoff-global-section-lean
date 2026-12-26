import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- An element of the cylindrical Sobolev space `cylW1p Γ₀`, a limit of weighted 1-jets `(g, w Dg)`, is
determined by its first (`L⁴`) component. -/
theorem cylW1p_ext_fst (Γ₀ : Finset ℂ) (x y : cylW1p Γ₀)
    (h : (x : CylJet1 Γ₀).1 = (y : CylJet1 Γ₀).1) : x = y := by
  sorry

end FiniteEnergyPlane
