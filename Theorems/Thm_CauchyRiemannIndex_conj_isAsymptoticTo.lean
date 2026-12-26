import Definitions.Def_CauchyRiemannIndex_Setting

namespace CauchyRiemannIndex

open Matrix

/-- If `S` is asymptotic to the loops `S±`, then the conjugated coefficient
`(s, t) ↦ -C S(s, t)ᵀ C` is asymptotic to the conjugated loops `t ↦ -C S±(t)ᵀ C`, where `C` is
complex conjugation on `ℂⁿ = ℝ²ⁿ`. -/
theorem conj_isAsymptoticTo (n : ℕ) (S : ℝ × ℝ → Mat n) (Splus Sminus : ℝ → Mat n)
    (hS : IsAsymptoticTo S Splus Sminus) :
    IsAsymptoticTo (fun x => -(conjMat n * (S x)ᵀ * conjMat n))
      (fun t => -(conjMat n * (Splus t)ᵀ * conjMat n))
      (fun t => -(conjMat n * (Sminus t)ᵀ * conjMat n)) := by
  sorry

end CauchyRiemannIndex
