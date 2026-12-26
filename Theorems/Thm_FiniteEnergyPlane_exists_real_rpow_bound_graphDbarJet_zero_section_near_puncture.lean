import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: decay of the zero-section graph
Cauchy–Riemann jet at a puncture. Let `u₀` be a `J̃_{p₀}`-holomorphic punctured disk with a
nondegenerate negative end at the puncture `w₀`, and `Φ` a graph chart around `u₀`. For some
`ε, r, β > 0` and `K`, at every `z` with `0 < |z - w₀| < ε` and every `p ∈ B(p₀, r)`, the jet
`J(p, z) = graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0` and its first two `p`-derivatives satisfy
`‖D^k_p J(p, z)‖ ≤ K |z - w₀|^β` (`k ≤ 2`, real power `β`). -/
theorem exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ)
    (hJ₀ : IsCompatibleXiStructure H (J p₀)) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hQ : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤
          K * ‖z - w₀‖ ^ β := by
  sorry

end FiniteEnergyPlane
