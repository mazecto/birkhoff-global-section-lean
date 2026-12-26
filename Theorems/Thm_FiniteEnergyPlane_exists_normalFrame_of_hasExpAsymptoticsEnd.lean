import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `S = H⁻¹(1) ⊂ ℝ⁴` be strictly star-shaped, `e` an embedded disk in `S` of radius `ρ` with nicely
elliptic point `z₀`, `J` a compatible complex structure on `ξ`, and `(Γ₀, u₀)` a punctured
`J̃`-holomorphic disk with boundary on `e(B_ρ)`, `Γ₀ ≠ ∅`, immersed on the closed disk minus `Γ₀`. Assume
every end converges exponentially to a trivial cylinder over a periodic orbit with sign `-1`. Then there
are a smooth family of real-linear maps `N z : ℂ → ℝ⁴` complementary to `Du₀(z)`, and smooth `1`-periodic
loops `c, v` in `ℂ` with `c t ∈ B_ρ`, `u₀(e^{2πit}) = e(c t)`, `N(e^{2πit}) 1 = De(c t)(v t)`, such that
at each `w ∈ Γ₀` the rescaled family `e^{-2(d - Ts)} N` converges exponentially in `C^∞` to a smooth
`1`-periodic `M(t)`, and `x`, `R(x)`, `M(t)` are linearly independent along the asymptotic orbit. -/
theorem exists_normalFrame_of_hasExpAsymptoticsEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      Function.Injective (fderivWithin ℝ u₀ (closedBall 0 1) z))
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (N : ℂ → ℂ →L[ℝ] V 1) (c v : ℝ → ℂ),
      ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v ∧ Function.Periodic c 1 ∧ Function.Periodic v 1 ∧
      (∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
        N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t)) ∧
      ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
        ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
        ExpDecayCInfty (fun p : ℝ × ℝ =>
          Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
        ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
          M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0 := by
  sorry

end FiniteEnergyPlane
