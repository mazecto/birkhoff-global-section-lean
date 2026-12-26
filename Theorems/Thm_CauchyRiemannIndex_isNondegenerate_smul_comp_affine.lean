import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- If `S∞` is a loop of symmetric matrices whose asymptotic operator `-J₀ ∂ₜ - S∞` is
nondegenerate, then for `ε = ±1` and any `c` the loop `t ↦ ε S∞(εt + c)` (shifted, and reversed
when `ε = -1`) is again a loop of symmetric matrices with nondegenerate asymptotic operator. -/
theorem isNondegenerate_smul_comp_affine (n : ℕ) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf)
    (hnd : IsNondegenerate Sinf) (ε c : ℝ) (hε : ε = 1 ∨ ε = -1) :
    IsSymLoop (fun t => ε • Sinf (ε * t + c)) ∧ IsNondegenerate (fun t => ε • Sinf (ε * t + c)) := by
  sorry

end CauchyRiemannIndex
