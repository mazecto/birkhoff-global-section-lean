import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Self-linking numbers under isotopies that are not transverse. Let `Γ` be a smooth family of
`1`-periodic loops in `ℝ⁴ \ {0}`, embedded after radial projection for `τ ∈ [0, 1]`. Let `X`, `E`, `η` be
smooth families of vectors along the loops such that `λ₀(Γ, X) > 0`, `Γ` and `E` are linearly
independent, and the covector `η` vanishes on `Γ` and `E` and is `1` on `X`. Suppose that every velocity
`Γ'` lies in the open half-plane `{a X + b E : a > 0}`. If `Γ 0` and `Γ 1` are positively transverse to
`ker λ₀`, then a linking number of `Γ 0` with its small push-offs along `Q₂ Γ` is also one of `Γ 1`. -/
theorem isLinkingNumber_pushOff_of_half_plane_isotopy (m : ℤ) (Γ X E η : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hXper : ∀ τ s, X τ (s + 1) = X τ s)
    (hηper : ∀ τ s, η τ (s + 1) = η τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hlX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (X τ s))
    (hΓE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, E τ s])
    (hηΓ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (Γ τ s) = 0)
    (hηE : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (E τ s) = 0)
    (hηX : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, dot4 (η τ s) (X τ s) = 1)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ∃ a b : ℝ, 0 < a ∧ deriv (Γ τ) s = a • X τ s + b • E τ s)
    (hl0 : ∀ s, 0 < liouvilleForm (Γ 0 s) (deriv (Γ 0) s))
    (hl1 : ∀ s, 0 < liouvilleForm (Γ 1 s) (deriv (Γ 1) s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 0 s))
        (fun s => radialNormalize (Γ 0 s + ε • quatQ2 (Γ 0 s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (Γ 1 s))
        (fun s => radialNormalize (Γ 1 s + ε • quatQ2 (Γ 1 s))) m := by sorry

end HryniewiczCriterion
