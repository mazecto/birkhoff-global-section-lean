import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Theorem 3.7; Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Proposition 3.2 and Lemmas
3.3–3.5. Let `e` be a special spanning disk for the prime orbit `P`, of positive area less than `C`, and suppose
every periodic orbit of period at most `C` is nondegenerate. Suppose there is no embedded punctured
`J̃`-holomorphic disk with boundary on `e`, winding once around `e z₀`, with `∫ u*dλ > 0` and with a
nonempty set of punctures, all negative and asymptotic to orbits of period at most `C`. If there is an embedded
`J̃`-holomorphic disk with boundary in the interior of `e`, winding once around `e z₀` and disjoint from
`ℝ × x(ℝ)`, then there is a sequence of such disks that converges, in `C^∞_loc` on the closed disk minus `0`,
to the trivial cylinder over `P`. -/
theorem exists_seq_disk_tendsto_trivialCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (hJe : ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
      IsDiskCurve H J e z₀ (closedBall 0 1) Γ u → IsEmbeddedOnDisk Γ u →
      0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
      ¬ ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ u : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0} := by
  sorry

end FiniteEnergyPlane
