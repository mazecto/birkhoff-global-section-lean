import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- The self-linking number of a prime periodic orbit on a strictly star-shaped level can be computed from
any positively transverse loop with the same radial projection. Let `γ` be a smooth `1`-periodic loop in
`ℝ⁴ \ {0}`, embedded after radial projection and positively transverse to `ker λ₀`, whose radial projection
has the same image as that of `P`. If `γ` has linking number `m` with its small push-offs along `Q₂ γ`, then
`P` has self-linking number `m`. -/
theorem hasSelfLinkingNumber_of_loop (m : ℤ) (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (γ : ℝ → R4)
    (hγ : ContDiff ℝ ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hpos : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m)
    (h1 : range (fun s => radialNormalize (γ s)) = radialNormalize '' P.image) :
    HasSelfLinkingNumber H P m := by sorry

end HryniewiczCriterion
