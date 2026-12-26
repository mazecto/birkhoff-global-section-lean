import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

/-- Uniform tangential difference-quotient bound on an upper half-ball under explicit constants,
`p > 2`. Write `H = {Im z > 0}`, `B⁺ = B(x₀, R₀) ∩ {Im z ≥ 0}` and `V = B(x₀, R₀) ∩ H` for a real
`x₀`, and let `0 < r` with `3 r ≤ R₀`. Let `u : ℂ → E` be continuous on `B⁺`, of class `C¹` on `V`,
with `∂ₛu + J(u) ∂ₜu = 0` on `V`, `u(x) ∈ L` for real `x ∈ B(x₀, R₀)`, and `Du ∈ L^p(V)`.
Assume, for a fixed linear map `J₀` and constants `Cf, CM, Λ, ε, A`:
* `‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ Cf ‖ξₛ + J₀ ξₜ‖_{L^p(H)}` for every compactly supported `ξ`,
  continuous on `{Im z ≥ 0}`, `C¹` on `H`, with `ξ(x) ∈ L` for real `x` and partials in `L^p(H)`;
* `‖ξ(z)‖ ≤ CM (‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)})` for `Im z ≥ 0` and every `ξ` continuous on
  `{Im z ≥ 0}`, `C¹` on `H`, with `tsupport ξ ⊆ B(x₀, 2 r)` and partials in `L^p(H)`;
* `‖J(u z) - J₀‖ ≤ ε` and `‖J(u z) - J(u z')‖ ≤ Λ ‖u z - u z'‖` on `B⁺`, with `0 ≤ ε`, `0 ≤ Λ`;
* `‖∂ₜu‖_{L^p(V)} ≤ A`, `Cf ε ≤ 1/4` and `Cf Λ CM A ≤ 1/4`.
Then there is `C` such that for every real `h` with `0 < |h| < r` the difference quotients
`h⁻¹ (∂ₛu(z + h) - ∂ₛu(z))` and `h⁻¹ (∂ₜu(z + h) - ∂ₜu(z))` have `L^p(B(x₀, r) ∩ H)` norms
summing to at most `C`. -/
theorem exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (L : Submodule ℝ E) (x₀ R₀ r : ℝ) (hr : 0 < r) (h3r : 3 * r ≤ R₀)
    (u : ℂ → E) (hc : ContinuousOn u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}))
    (hs : ContDiffOn ℝ 1 u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im}))
    (hhol : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hbdry : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) R₀ → u x ∈ L)
    (hLp : MemLp (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})))
    (J₀ : E →L[ℝ] E) (Cf CM Λ ε A : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε)
    (hCf : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal Cf * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hCM : ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (x₀ : ℂ) (2 * r) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal CM *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (hJε : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J₀‖ ≤ ε)
    (hJΛ : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
      ∀ z' ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J (u z')‖ ≤ Λ * ‖u z - u z'‖)
    (hA : eLpNorm (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal A)
    (hsm1 : Cf * ε ≤ 1 / 4) (hsm2 : Cf * Λ * CM * A ≤ 1 / 4) :
    ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < r →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  sorry

end FiniteEnergyPlane
