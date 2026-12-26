import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The winding number of a loop in `ℂ \ {0}` is unchanged by a degree-one reparametrization:
if `ψ : ℝ → ℝ` is continuous with `ψ (t + 1) = ψ t + 1` for all `t`, then `f ∘ ψ` has the same
winding number as `f`. -/
theorem hasLoopWind_comp_of_map_add_one {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) :
    HasLoopWind (fun t => f (ψ t)) k := by
  sorry

end FiniteEnergyPlane
