import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- If `S∞` is a loop of symmetric matrices whose asymptotic operator `-J₀ ∂ₜ - S∞` is
nondegenerate, then so is the conjugated loop `t ↦ -C S∞(t)ᵀ C`, where `C` is complex
conjugation on `ℂⁿ = ℝ²ⁿ`. -/
theorem conj_loop_isSymLoop_isNondegenerate (n : ℕ) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf)
    (hnd : IsNondegenerate Sinf) :
    IsSymLoop (fun t => -(conjMat n * (Sinf t)ᵀ * conjMat n)) ∧
      IsNondegenerate (fun t => -(conjMat n * (Sinf t)ᵀ * conjMat n)) := by
  sorry

end CauchyRiemannIndex
