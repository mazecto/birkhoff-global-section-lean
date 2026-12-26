import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the graph Cauchy–Riemann operator of a
graph chart around one punctured disk captures the disks that are close in `C¹` with exponential
control on the ends. Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in
`exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk`, and `Φ` a graph chart of width `c` around
`(Γ₀, u₀)` whose fibres over real `b` on the unit circle
lift continuously to the parameter disk, `Φ (e^{2πit}, b) = e (g (t, b))` with values of `g` in `B_ρ`. Then for every `α > 0` there is `r₀ > 0` such that for every `0 < r ≤ r₀` and every
neighbourhood `W` of `(p₀, 0)` in `Λ × cylW2p Γ₀` there is `ε > 0` such that every disk `u` of the
same kind for `J̃ p`, with `‖p‖ < δ`, `‖p - p₀‖ < ε` and `IsExpC1Close H r α ε Γ u Γ₀ u₀`, whose
boundary loop in the parameter disk is uniformly `ε`-close to that of `u₀`, yields a
zero `(p, x) ∈ W` of `graphDbarOp H J Φ Γ₀`. -/
theorem graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk (H : V 1 → ℝ)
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
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ W ∈ 𝓝 ((p₀, 0) : Λ × cylW2p Γ₀),
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ x : cylW2p Γ₀, (p, x) ∈ W ∧ graphDbarOp H J Φ Γ₀ (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
