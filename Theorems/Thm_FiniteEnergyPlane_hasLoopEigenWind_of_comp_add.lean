import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- Windings of loop eigenfunctions are unchanged by a shift of the loop: if `S∞(· + c)` has
eigenvalue `μ` of winding `k`, then so does `S∞`. -/
theorem hasLoopEigenWind_of_comp_add (Sinf : ℝ → CauchyRiemannIndex.Mat 1) (c μ : ℝ) (k : ℤ)
    (h : HasLoopEigenWind (fun t => Sinf (t + c)) μ k) : HasLoopEigenWind Sinf μ k := by
  sorry

end FiniteEnergyPlane
