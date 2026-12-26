import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the zero-section graph Cauchy–Riemann
jet is controlled by the contact-plane part of the zero section. Let `(p, x) ↦ J p x` be smooth,
`p₀` a parameter and `C` a constant. There are `r > 0` and `M` with the following property. Let
`Ψ : ℂ × ℂ → V 1` be a chart that is `C²` at `(0, 0)`, with derivatives of order at most `2` at
`(0, 0)` bounded by `C`, `‖Ψ (0, 0)‖ ≥ C⁻¹` and `‖v‖ ≤ C ‖DΨ(0, 0) v‖`, and whose zero-section defect
for `J̃_{p₀} = Jtilde H (J p₀)` vanishes near `0`. Put
`π(q) = (J̃_{id} - J̃_0)(Ψ (q, 0)) (∂₁Ψ(q, 0))`, the contact-plane part of the derivative of the zero
section (`id` and `0` the constant fields). Then, for `p ∈ B(p₀, r)` and `k ≤ 2`, the unweighted jet
`graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0` satisfies
`‖D^k_p jet‖ ≤ M (‖π(0)‖ + ‖Dπ(0)‖)`. -/
theorem exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (C : ℝ) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ Ψ : ℂ × ℂ → V 1, ContDiffAt ℝ 2 Ψ (0, 0) →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) → C⁻¹ ≤ ‖Ψ (0, 0)‖ →
      (∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) →
      (∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0) = 0) →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖ ≤
          M * (‖(fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖ +
            ‖fderiv ℝ (fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖) := by
  sorry

end FiniteEnergyPlane
