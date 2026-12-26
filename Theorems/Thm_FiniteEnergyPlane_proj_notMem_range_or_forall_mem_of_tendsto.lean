import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Limits of curves missing a trivial cylinder. Let `P = (x, T)` be a periodic Reeb orbit and `U ⊆ ℂ` open and
preconnected. Let `u` be a finite-energy `J̃`-holomorphic immersion on `U`, and let finite-energy `J̃`-holomorphic
curves `u_n` on `U`, none of which meets `ℝ × x(ℝ)` (that is, `proj ∘ u_n` avoids `x(ℝ)` on `U`), converge to `u`
in `C^∞_loc(U)`. Then either `u` does not meet `ℝ × x(ℝ)` on `U`, or `u(U) ⊆ ℝ × x(ℝ)`. -/
theorem proj_notMem_range_or_forall_mem_of_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (u : ℂ → V 1) (un : ℕ → ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J U u) (hui : ∀ z ∈ U, Function.Injective (fderiv ℝ u z))
    (hun : ∀ n, IsFiniteEnergyCurve H J U (un n))
    (hconv : JHolomorphic.TendstoCInftyLocOn un u U)
    (hdis : ∀ n, ∀ z ∈ U, proj H (un n z) ∉ Set.range P.x) :
    (∀ z ∈ U, proj H (u z) ∉ Set.range P.x) ∨ ∀ z ∈ U, proj H (u z) ∈ Set.range P.x := by
  sorry

end FiniteEnergyPlane
