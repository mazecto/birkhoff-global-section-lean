import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology Asymptotics

/-- A curve that stays, near `θ₀`, inside the image of a prime periodic Reeb orbit has its
derivative at `θ₀` on the Reeb line: `γ'(θ₀) = λ₀(γ'(θ₀)) R(γ(θ₀))`. -/
theorem eq_liouville_smul_reeb_of_hasDerivAt_of_mem_range {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsPrime) (γ : ℝ → V n)
    (γ' : V n) (θ₀ : ℝ) (hγ : HasDerivAt γ γ' θ₀)
    (hmem : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ Set.range P.x) :
    γ' = liouville (γ θ₀) γ' • reeb H (γ θ₀) := by
  sorry

end FiniteEnergyPlane
