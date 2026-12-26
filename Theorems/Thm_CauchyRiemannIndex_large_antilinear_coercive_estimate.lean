import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- A coercive estimate for a Cauchy–Riemann operator with a large antilinear term (Wendl,
Lecture 5, setting of § 5.5). Let `β : ℝ × S¹ → ℂ` be smooth and `1`-periodic in `t`, with bounded
derivative and with `|β|` bounded below for large `|s|`; let its zeros (mod `t ↦ t + 1`) be the
finite sets `Z⁺` and `Z⁻`, with `β(ζ + z) = z` for `ζ ∈ Z⁺` and `β(ζ + z) = z̄` for `ζ ∈ Z⁻` on the
disc `|z| < r`. Then there are `A` and `σ₀ > 0` such that for every `σ ≥ σ₀` there are smooth
compactly supported sections `Φ_ζ` (`ζ ∈ Z⁺`) with
`‖η‖²_{L²} ≤ (A/σ) ‖∂ₛη + J₀∂ₜη + σ β η̄‖²_{L²} + Σ_{ζ ∈ Z⁺} ⟨Φ_ζ, η⟩²_{L²}`
for every test section `η` of the cylinder. -/
theorem large_antilinear_coercive_estimate (β : ℝ × ℝ → ℂ) (hβ : ContDiff ℝ ∞ β)
    (hβper : ∀ s t, β (s, t + 1) = β (s, t))
    (hβC1 : ∃ C : ℝ, ∀ x, ‖fderiv ℝ β x‖ ≤ C)
    (hβends : ∃ (R c : ℝ), 0 < c ∧ ∀ s t, R ≤ |s| → c ≤ ‖β (s, t)‖ ∧ ‖β (s, t)‖ ≤ 1 / c)
    (Zplus Zminus : Finset (ℝ × ℝ)) (hZ : ∀ ζ ∈ Zplus ∪ Zminus, 0 ≤ ζ.2 ∧ ζ.2 < 1)
    (hdisj : Disjoint Zplus Zminus)
    (hzero : ∀ x : ℝ × ℝ, β x = 0 ↔ ∃ ζ ∈ Zplus ∪ Zminus, ∃ m : ℤ, x = (ζ.1, ζ.2 + m))
    (r : ℝ) (hr : 0 < r)
    (hplusZ : ∀ ζ ∈ Zplus, ∀ z : ℂ, ‖z‖ < r → β (ζ.1 + z.re, ζ.2 + z.im) = z)
    (hminusZ : ∀ ζ ∈ Zminus, ∀ z : ℂ, ‖z‖ < r → β (ζ.1 + z.re, ζ.2 + z.im) = (starRingEnd ℂ) z) :
    ∃ A σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀, ∃ Φ : ℝ × ℝ → ℝ × ℝ → Vec 1,
      (∀ ζ ∈ Zplus, IsTestSection (Φ ζ)) ∧
      ∀ η : ℝ × ℝ → Vec 1, IsTestSection η →
        ∫ x, ‖η x‖ ^ 2 ∂cylMeasure ≤
          A / σ * ∫ x, ‖crOp (fun x => σ • antilinearMat (β x)) η x‖ ^ 2 ∂cylMeasure +
            ∑ ζ ∈ Zplus, (∫ x, ⟪Φ ζ x, η x⟫ ∂cylMeasure) ^ 2 := by
  sorry

end CauchyRiemannIndex
