import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Normal form of an asymptotic Cauchy–Riemann operator.** Suppose that along the cylindrical end `cylEndAt w₀`
the coefficients `E` and `B̃ = cylCRCoeff E B w₀` converge in `C^∞` to smooth `1`-periodic families `Einf t`, `Binf t` of
real-linear maps of `ℂ`, with `Einf t ∘ Einf t = -1`. Suppose that there is a smooth `1`-periodic function `a` without zeros
with `a' = -tr (Binf) a`, and that `v' = Binf v` has no nonzero `1`-periodic solution. Then in some frame the operator with
coefficients `E, B` is asymptotic at `w₀` to `∂ₛ + J₀ ∂ₜ + S(t)`, with a loop `S` of symmetric matrices such that
`-J₀ ∂ₜ - S` is nondegenerate. -/
theorem exists_isCRAsymptotic_isNondegenerate_of_tendstoZeroCInfty (E B : ℂ → ℂ →L[ℝ] ℂ) (w₀ : ℂ)
    (Einf Binf : ℝ → ℂ →L[ℝ] ℂ) (hEs : ContDiff ℝ ∞ Einf) (hBs : ContDiff ℝ ∞ Binf)
    (hEp : Function.Periodic Einf 1) (hBp : Function.Periodic Binf 1)
    (hsq : ∀ t, (Einf t).comp (Einf t) = -ContinuousLinearMap.id ℝ ℂ)
    (hE : TendstoZeroCInfty (fun p : ℝ × ℝ => E (cylEndAt w₀ p.1 p.2) - Einf p.2))
    (hB : TendstoZeroCInfty (fun p : ℝ × ℝ => cylCRCoeff E B w₀ p - Binf p.2))
    (a : ℝ → ℝ) (has : ContDiff ℝ ∞ a) (hap : Function.Periodic a 1) (ha0 : ∀ t, a t ≠ 0)
    (had : ∀ t, deriv a t = -((Binf t 1).re + (Binf t Complex.I).im) * a t)
    (hper : ∀ v : ℝ → ℂ, (∀ t, HasDerivAt v (Binf t (v t)) t) → Function.Periodic v 1 → ∀ t, v t = 0) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ),
      IsCRAsymptotic E B w₀ S N ∧ CauchyRiemannIndex.IsNondegenerate S := by
  sorry

end FiniteEnergyPlane
