import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: punctured disks close to an embedded punctured
disk give small sections with zero fibre defect in a graph chart. Setting, family `p ↦ J p`, base disk `(p₀, Γ₀, u₀)` and chart
`Φ` of width `c` as in `graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk`; `w = cylWeight Γ₀`.
For every `α > 0` there are `r₀ > 0` and `β > 0`, for every `0 < r ≤ r₀` a constant `K`, and for every
`κ > 0` an `ε > 0` such that every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`, `‖p - p₀‖ < ε`,
`IsExpC1Close H r α ε Γ u Γ₀ u₀` and boundary loop uniformly `ε`-close to that of `u₀` in the parameter
disk, yields a section `v : ℂ → ℂ`, smooth off `Γ₀` and real on the unit circle, such that on the open unit
disk minus `Γ₀`: `‖v‖ < c`, `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β`, `w ^ 3 ‖D³v‖ ≤ K`, and the fibre defect
`graphDbarPoint Φ (Jtilde H (J p)) (z, v z, Dv z)` vanishes. -/
theorem exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ K : ℝ, ∀ κ : ℝ, 0 < κ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
            ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
            cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K ∧
            graphDbarPoint Φ (Jtilde H (J p)) (z, v z, iteratedFDeriv ℝ 1 v z) = 0 := by
  sorry

end FiniteEnergyPlane
