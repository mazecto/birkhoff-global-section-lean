import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Interior `L^p` estimate for the cut-off directional derivative `β · Du(·) e` (`‖e‖ ≤ 1`) of a
smooth solution `u` of the differentiated nonlinear Cauchy–Riemann equation
`∂ₛξ + J_c(u) ∂ₜξ + DJ_c(u)[ξ] ∂ₜu = 0`, `ξ = Du(·) e`, on a disc `B(z₀, r) ⊆ U`.
Here `CF` is a constant of the `L^p` estimate for `∂ₛ + J₀ ∂ₜ`, `CK` a constant of the sup bound
`‖g‖_∞ ≤ CK r^{1-2/p} (‖∂ₛg‖_p + ‖∂ₜg‖_p)` for `C¹` maps supported in a disc of radius `r`, `β` is
a smooth cutoff supported in the disc with `‖Dβ‖ ≤ Bβ`, `‖J₀ - J_c(u)‖ ≤ η` and `‖DJ_c(u)‖ ≤ Λ` on
the disc, `‖J₀‖ ≤ A`, and `‖Du‖_{L^p(B(z₀,r))} ≤ M`. If `CF η ≤ 1/4` and
`CF Λ CK r^{1-2/p} M ≤ 1/4`, then the `L^p` norms of `∂ₛ(βξ)` and `∂ₜ(βξ)` add up to at most
`2 CF Bβ (1 + A + η) M`. -/
theorem eLpNorm_fderiv_smul_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (CF CK : ℝ) (hCF : 0 ≤ CF) (hCK : 0 ≤ CK)
    (J₀ : E →L[ℝ] E)
    (hF : ∀ g : ℂ → E, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm (fun z => fderiv ℝ g z 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => fderiv ℝ g z Complex.I) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal CF *
          eLpNorm (fun z => fderiv ℝ g z 1 + J₀ (fderiv ℝ g z Complex.I)) (ENNReal.ofReal p)
            volume)
    (hK : ∀ (c : ℂ) (r : ℝ), 0 < r → ∀ g : ℂ → E, ContDiff ℝ 1 g →
      tsupport g ⊆ ball c r → ∀ z, ‖g z‖ₑ ≤ ENNReal.ofReal (CK * r ^ (1 - 2 / p)) *
        (eLpNorm (fun y => fderiv ℝ g y 1) (ENNReal.ofReal p) volume +
          eLpNorm (fun y => fderiv ℝ g y Complex.I) (ENNReal.ofReal p) volume))
    (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E) (hu : ContDiffOn ℝ ∞ u U)
    (Jc : E → E →L[ℝ] E) (e : ℂ) (he : ‖e‖ ≤ 1)
    (heq : ∀ z ∈ U, fderiv ℝ (fun y => fderiv ℝ u y e) z 1 +
      (Jc (u z) (fderiv ℝ (fun y => fderiv ℝ u y e) z Complex.I) +
        fderiv ℝ Jc (u z) (fderiv ℝ u z e) (fderiv ℝ u z Complex.I)) = 0)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (hball : ball z₀ r ⊆ U)
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ ball z₀ r)
    (Bβ : ℝ) (hBβ : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ)
    (η Λ A M : ℝ) (hη0 : 0 ≤ η) (hΛ0 : 0 ≤ Λ) (hM0 : 0 ≤ M)
    (hη : ∀ z ∈ ball z₀ r, ‖J₀ - Jc (u z)‖ ≤ η)
    (hΛ : ∀ z ∈ ball z₀ r, ‖fderiv ℝ Jc (u z)‖ ≤ Λ) (hA : ‖J₀‖ ≤ A)
    (hM : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict (ball z₀ r)) ≤
      ENNReal.ofReal M)
    (hs1 : CF * η ≤ 1 / 4) (hs2 : CF * Λ * (CK * r ^ (1 - 2 / p)) * M ≤ 1 / 4) :
    eLpNorm (fun z => fderiv ℝ (fun y => β y • fderiv ℝ u y e) z 1) (ENNReal.ofReal p) volume +
        eLpNorm (fun z => fderiv ℝ (fun y => β y • fderiv ℝ u y e) z Complex.I)
          (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (CF * (Bβ * (1 + A + η) * M))) := by
  sorry

end JHolomorphic
