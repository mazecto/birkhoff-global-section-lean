import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology Asymptotics

/-- Near a point `q = x(τ₀)` of a prime periodic Reeb orbit `P = (x, T)`, every continuous linear map
`L` killing the Reeb vector `R(q)` satisfies `L(p - q) = o(‖p - q‖)` as `p → q` inside `x(ℝ)`. -/
theorem isLittleO_sub_nhdsWithin_range_of_isPrime {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsPrime) (τ₀ : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : V n →L[ℝ] F)
    (hL : L (reeb H (P.x τ₀)) = 0) :
    (fun p => L (p - P.x τ₀)) =o[𝓝[Set.range P.x] (P.x τ₀)] (fun p => p - P.x τ₀) := by
  sorry

end FiniteEnergyPlane
