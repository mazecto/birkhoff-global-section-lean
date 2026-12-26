import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- An element of the cylindrical Sobolev space `cylW2p Γ₀`, a limit of weighted 2-jets
`(v, w Dv, w² D²v)`, is determined by its first (`L⁴`) component. -/
theorem cylW2p_ext_fst (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (x y : cylW2p Γ₀)
    (h : (x : CylJet2 Γ₀).1 = (y : CylJet2 Γ₀).1) : x = y := by
  sorry

end FiniteEnergyPlane
