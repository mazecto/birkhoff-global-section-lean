import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: in the setting of
`graphDbarOp_contDiffOn_puncturedDisk`, write the pointwise graph Cauchy–Riemann jet in the weighted
variables `(b, X, Y) = (v, w Dv, w² D²v)`, `w = cylWeight Γ₀`. On the punctured open unit disk, for
`p` near `p₀` and `(b, X)` near `0`, it is continuous, `C³` in `(p, b, X, Y)`, and its derivatives of
order at most `3` are bounded by `K (1 + ‖Y‖)`, uniformly in `z`. -/
theorem graphDbarJet_rescaled_bounds_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∃ K : ℝ,
      (∀ p ∈ ball p₀ r, ContinuousOn (fun w : ℂ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J p)) Γ₀ w.1 w.2.1.1 ((cylWeight Γ₀ w.1)⁻¹ • w.2.1.2) (((cylWeight Γ₀ w.1)⁻¹) ^ 2 • w.2.2))
        ((ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      (∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ContDiffOn ℝ 3 (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2))
        (ball p₀ r ×ˢ (ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁ ×ˢ univ))) ∧
      ∀ k ≤ 3, ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : ℂ × (ℂ [×1]→L[ℝ] ℂ)) c₁, ∀ Q : (ℂ [×2]→L[ℝ] ℂ),
        ‖iteratedFDeriv ℝ k (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2) (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) (p, a, Q)‖ ≤ K * (1 + ‖Q‖) := by
  sorry

end FiniteEnergyPlane
