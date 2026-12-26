import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace CauchyRiemannIndex

open Matrix

/-- Let `T : ℝ → ℝ^{2×2}` be pointwise symmetric with entries bounded by `K`, and let
`γ : ℝ → ℂ` be a differentiable `1`-periodic loop with `m ≤ |γ(t)|` (`m ≥ 0`) and
`|γ'(t)| ≤ D`. If `σ > 0` and `4K² + 2σD < σ²m²`, then the asymptotic operator
`η ↦ -J₀ η' - T η - σ γ η̄` is nondegenerate. -/
theorem isNondegenerate_add_smul_antilinearMat (T : ℝ → Mat 1) (hT : ∀ t, (T t).IsSymm)
    (K : ℝ) (hK : ∀ t i j, |T t i j| ≤ K) (γ γ' : ℝ → ℂ) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hper : Function.Periodic γ 1) (m D : ℝ) (hm0 : 0 ≤ m) (hm : ∀ t, m ≤ ‖γ t‖)
    (hD : ∀ t, ‖γ' t‖ ≤ D) (σ : ℝ) (hσ : 0 < σ)
    (hbig : 4 * K ^ 2 + 2 * σ * D < σ ^ 2 * m ^ 2) :
    IsNondegenerate (fun t => T t + σ • antilinearMat (γ t)) := by
  sorry

end CauchyRiemannIndex
