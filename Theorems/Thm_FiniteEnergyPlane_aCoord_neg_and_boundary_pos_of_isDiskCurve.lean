import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Lemma 19; Hofer–Wysocki–Zehnder (1995), Lemma 2.2. Let `u` be a punctured `J̃`-holomorphic
disk with boundary on an embedded disk `e`, with `a → -∞` at every puncture. Then `a < 0` in the interior, and
the boundary loop of `u` is positively transverse to `ξ`. If there are no punctures, then `∫ u*dλ > 0`. -/
theorem aCoord_neg_and_boundary_pos_of_isDiskCurve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (z₀ : ℂ) (A : Set ℂ) (hA : A ⊆ ball 0 ρ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ A Γ u)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (u w)) (𝓝[≠] z) atBot) :
    (∀ z ∈ ball (0 : ℂ) 1 \ Γ, aCoord H (u z) < 0) ∧
      (∀ t : ℝ, 0 < liouville (u (ccwLoop 1 t)) (deriv (fun s => u (ccwLoop 1 s)) t)) ∧
      (Γ = ∅ → 0 < dlambdaEnergy H (ball 0 1) u) := by
  sorry

end FiniteEnergyPlane
