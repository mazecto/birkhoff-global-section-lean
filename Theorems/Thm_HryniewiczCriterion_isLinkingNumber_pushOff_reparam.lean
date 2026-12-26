import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.Def_HryniewiczCriterion_SelfLinking

namespace HryniewiczCriterion

open scoped ContDiff

/-- Let `γ` be a smooth `1`-periodic loop in `ℝ⁴ \ {0}`, embedded after radial projection and positively
transverse to `ker λ₀`. The linking number of `γ` with its small push-offs along `Q₂ γ` does not change if `γ`
is reparametrized by an orientation-preserving diffeomorphism `h` of the circle, rescaled by a positive
function `κ`, and pushed off along `a Q₂ + b` with `a > 0`. -/
theorem isLinkingNumber_pushOff_reparam (m : ℤ) (γ : ℝ → R4) (hγ : ContDiff ℝ ∞ γ)
    (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (h κ a b : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hh1 : ∀ s, h (s + 1) = h s + 1)
    (hhd : ∀ s, 0 < deriv h s) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκp : ∀ s, κ (s + 1) = κ s) (hap : ∀ s, a (s + 1) = a s) (hbp : ∀ s, b (s + 1) = b s)
    (hκ0 : ∀ s, 0 < κ s) (ha0 : ∀ s, 0 < a s)
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (κ s • γ (h s)))
        (fun s => radialNormalize (κ s • γ (h s) +
          ε • (a s • quatQ2 (κ s • γ (h s)) + b s • (κ s • γ (h s))))) m := by sorry

end HryniewiczCriterion
