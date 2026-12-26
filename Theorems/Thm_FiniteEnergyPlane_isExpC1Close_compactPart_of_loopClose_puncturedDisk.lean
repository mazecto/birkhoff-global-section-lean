import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11, compact part: setting, family `p ↦ J p`, base
disk `(p₀, Γ₀, u₀)` and `η`-closeness as in `isExpC1Close_of_close_puncturedDisk`. For every `r > 0` and
every `ε' > 0` there is `ε > 0` such that every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`, that is
`η`-close to `(p₀, Γ₀, u₀)` for some `0 < η ≤ ε`, and whose boundary loop is uniformly `η`-close to that of `u₀` in the parameter plane: the loops `c`, `c₀` with `u (e^{2πit}) = e (c t)` and `u₀ (e^{2πit}) = e (c₀ t)` given by `IsDiskCurve` satisfy `dist (c t) (c₀ t) < η` for all `t`, has symplectization coordinates
and first derivatives (within the closed unit disk) less than `ε'` apart from those of `u₀` at every point
of the closed unit disk at distance at least `r` from `Γ ∪ Γ₀`. -/
theorem isExpC1Close_compactPart_of_loopClose_puncturedDisk (H : V 1 → ℝ)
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
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∀ r : ℝ, 0 < r → ∀ ε' : ℝ, 0 < ε' →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η →
          (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
            ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
          ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < ε' ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < ε' := by
  sorry

end FiniteEnergyPlane
