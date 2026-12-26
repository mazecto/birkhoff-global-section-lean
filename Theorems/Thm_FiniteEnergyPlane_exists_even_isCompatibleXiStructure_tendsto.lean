import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Winding

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let strictly star-shaped Hamiltonians `Hs k` converge to `H` in `C^∞_loc`. There are compatible complex structures `J` on the contact planes of `H⁻¹(1)` and `Js k` on those of `(Hs k)⁻¹(1)` with `Js k → J` in `C^∞_loc`, and `J (-x) = J x` for all `x` if `H` is even. -/
theorem exists_even_isCompatibleXiStructure_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) :
    ∃ (J : V 1 → V 1 →L[ℝ] V 1) (Js : ℕ → V 1 → V 1 →L[ℝ] V 1),
      IsCompatibleXiStructure H J ∧ (∀ k, IsCompatibleXiStructure (Hs k) (Js k)) ∧
      JHolomorphic.TendstoCInftyLocOn Js J Set.univ ∧
      ((∀ x, H (-x) = H x) → ∀ x, J (-x) = J x) := by
  sorry

end FiniteEnergyPlane
