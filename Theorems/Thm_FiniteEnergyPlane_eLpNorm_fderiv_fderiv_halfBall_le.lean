import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Explicit local `L^p` bound on second derivatives on a half-ball at a totally real boundary,
`p > 2`. Assume the half-plane estimate for `∂ₛ + J₀ ∂ₜ` with constant `CF` (boundary subspace `L`)
and the half-plane sup bound with constant `CK`. Let `u` be `C^∞` on `B(x₀, r) ∩ {Im z ≥ 0}`
(`x₀` real), `Jc`-holomorphic on `V = B(x₀, r) ∩ {Im z > 0}` with values in `O`, `u(x) ∈ L` for real
`x`, and let `β` be a cutoff with `tsupport β ⊆ B(x₀, r)`, `β = 1` on `B(x₀, r/2)`, `‖Dβ‖ ≤ Bβ`.
If `‖J₀ - Jc(u)‖ ≤ η`, `‖DJc(u)‖ ≤ Λ` on `V`, `‖J₀‖ ≤ A`, `‖Du‖_{L^p(V)} ≤ M`, `CF η ≤ 1/4` and
`CF Λ CK r^{1-2/p} M ≤ 1/4`, then `‖D²u‖_{L^p(B(x₀, r/2) ∩ {Im z > 0})}` is bounded by
`4 CF Bβ (1 + A + η) M (1 + A + η + Λ CK r^{1-2/p} M)`. -/
theorem eLpNorm_fderiv_fderiv_halfBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (CF CK : ℝ) (hCF : 0 ≤ CF)
    (hCK : 0 ≤ CK) (L : Submodule ℝ E) (J₀ : E →L[ℝ] E)
    (hF : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal CF * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hK : ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (CK * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (x₀ r : ℝ) (hr : 0 < r) (u : ℂ → E)
    (hu : ContDiffOn ℝ ∞ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (huL : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r → u x ∈ L)
    (Jc : E → E →L[ℝ] E) (O : Set E) (hJc : JHolomorphic.IsAlmostComplexOn Jc O)
    (huO : Set.MapsTo u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) O)
    (hhol : JHolomorphic.IsJHolomorphicOn Jc (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) u)
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r)
    (hβ1 : ∀ z ∈ ball (x₀ : ℂ) (r / 2), β z = 1) (Bβ : ℝ) (hBβ : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ)
    (η Λ A M : ℝ) (hη0 : 0 ≤ η) (hΛ0 : 0 ≤ Λ) (hA0 : 0 ≤ A) (hM0 : 0 ≤ M)
    (hη : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖J₀ - Jc (u z)‖ ≤ η)
    (hΛ : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ Jc (u z)‖ ≤ Λ)
    (hA : ‖J₀‖ ≤ A)
    (hM : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal M)
    (hs1 : CF * η ≤ 1 / 4) (hs2 : CF * Λ * (CK * r ^ (1 - 2 / p)) * M ≤ 1 / 4) :
    eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im})) ≤
      ENNReal.ofReal (4 * (CF * (Bβ * (1 + A + η) * M)) *
        (1 + A + η + Λ * (CK * r ^ (1 - 2 / p)) * M)) := by
  sorry

end FiniteEnergyPlane
