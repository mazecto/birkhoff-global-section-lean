import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), (3.10)–(3.15) and Lemma 3.3; Hryniewicz (2014), § 3.2. Let `e` be a special spanning disk for the prime orbit `P`, of positive area less than `C`, and
suppose every periodic orbit of period at most `C` is nondegenerate. Let `u_n` be embedded `J̃`-holomorphic
disks whose boundary loops lie in `e(K)` for a fixed compact `K` in the closed unit disk, `z₀ ∉ K`, wind once around
`e z₀`, and meet the leaves through three fixed distinct points of the unit circle at `1, i, -1`. Then a
subsequence converges in `C^∞_loc` on the closed disk minus a finite set `Γ` of interior points to a punctured
`J̃`-holomorphic disk `v` with boundary on `e`, whose punctures are negative and asymptotic to orbits of period
at most `C`. Either `∫ v*dλ = 0`, or `v` is an embedding. -/
theorem exists_subseq_tendsto_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n))
    (hl : ∀ n, SameLeaf e (c n 0) q₁ ∧ SameLeaf e (c n (1 / 4)) q₂ ∧ SameLeaf e (c n (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (v : ℂ → V 1),
      IsDiskCurve H J e z₀ K Γ v ∧
      TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) Γ ∧
      (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt z) Q (-1)) ∧
      (dlambdaEnergy H (ball 0 1 \ Γ) v = 0 ∨ IsEmbeddedOnDisk Γ v) := by
  sorry

end FiniteEnergyPlane
