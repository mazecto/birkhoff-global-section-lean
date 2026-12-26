import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz–Salomão (2011), § 5.3 (the paragraphs after Lemma 5.18 and Proposition 5.19); Hryniewicz (2014),
proof of Theorem 3.4. Let `e` be a special spanning disk for the prime orbit `P` with area less than `C`, and suppose
every periodic orbit of period at most `C` is nondegenerate with Conley–Zehnder index at least `3`. Let `u_n` be
embedded `J̃`-holomorphic disks with boundary on `e` winding once around `e z₀`, whose projections miss the orbit,
which converge in `C^∞_loc` on the closed disk minus `0` to the trivial cylinder over `P`, and whose `ξ`-derivative
eventually vanishes nowhere in the open disk. Suppose `v` is a `C^∞_loc` limit on `ℂ \ Γ` of rescalings
`(c_n · u_{φ n})(z_n + δ_n w)` with `z_n → 0`, `δ_n → 0`, `δ_n > 0`, that `v` has finite energy, is asymptotic
to `P` at `∞`, has positive `dλ`-energy, and that its punctures in `Γ` are negative and asymptotic to orbits of
period at most `C`. Then `v` is an embedded fast finite-energy plane. -/
theorem isFastPlane_and_isEmbeddedPlane_of_rescaled_limit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (hconv : TendstoCInftyLocWithin u (trivialCylinder P) (closedBall 0 1) {0})
    (hpi : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, piDs H (u n) z ≠ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hz : Tendsto z atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) (hδ₀ : ∀ n, 0 < δ n)
    (hv : JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
      (Γ : Set ℂ)ᶜ)
    (hvf : IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v) (hvP : IsNondegenerateEnd H v cylInf P 1)
    (hvE : 0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v)
    (hΓ : ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1)) :
    IsFastPlane H J v ∧ IsEmbeddedPlane v := by
  sorry

end FiniteEnergyPlane
