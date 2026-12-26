import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `S∞` be a smooth loop of symmetric `2 × 2` matrices and `A = -J₀ ∂ₜ - S∞`. If a differentiable loop `ζ` in
`ℝ² \ {0}` of winding number `k` satisfies `⟨A ζ, ζ⟩ ≤ ν ‖ζ‖²` at every `t`, then `A` has an eigenvalue `μ ≤ ν` whose
eigenfunctions have winding number `k`. -/
theorem exists_hasLoopEigenWind_le_of_inner_le (Sinf : ℝ → CauchyRiemannIndex.Mat 1)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf)
    (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) (ν : ℝ) (k : ℤ)
    (ζ ζ' : ℝ → CauchyRiemannIndex.Vec 1) (hζ : ∀ t, HasDerivAt ζ (ζ' t) t)
    (hk : HasLoopWind (fun t => vecToC (ζ t)) k)
    (hle : ∀ t, inner ℝ (-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) (ζ' t)) -
      Matrix.toEuclideanLin (Sinf t) (ζ t)) (ζ t) ≤ ν * ‖ζ t‖ ^ 2) :
    ∃ μ ≤ ν, HasLoopEigenWind Sinf μ k := by
  sorry

end FiniteEnergyPlane
