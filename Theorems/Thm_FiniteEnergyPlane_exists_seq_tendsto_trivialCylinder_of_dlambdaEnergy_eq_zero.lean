import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Lemmas 3.4 and 3.5; Hryniewicz (2014), Theorem 3.7.
Let `e` be a special spanning disk for the prime orbit `P`. Let `u n` be embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, which
converge in `C^∞_loc` on the closed disk minus a finite set `Γ` to a punctured `J̃`-holomorphic disk `v` with
boundary loop in `e` of the closed disk winding once around `e z₀`. Suppose every point of `Γ` is a negative
nondegenerate puncture of `v` and `∫ v*dλ = 0`. Then there is a sequence of embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, that converges
in `C^∞_loc` on the closed disk minus `0` to the trivial half-cylinder `trivialCylinder P` over `P`. -/
theorem exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ w : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (w n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin w (trivialCylinder P) (closedBall 0 1) {0} := by
  sorry

end FiniteEnergyPlane
