import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2012), Lemma 5.7; Hryniewicz (2014), § 3.2 (34) and Lemma 3.8. Let `P` be prime, and suppose every
periodic orbit of period at most `C` is nondegenerate. Let `u_n` be `J̃`-holomorphic maps on the open unit disk of
Hofer energy at most `C`, converging in `C^∞_loc` on the punctured disk to the trivial cylinder over `P`. After
passing to a subsequence there are `z_n → 0`, `δ_n → 0`, `δ_n > 0`, and `c_n ∈ ℝ` such that
`(c_n · u_n)(z_n + δ_n z)` converges in `C^∞_loc` on `ℂ \ Γ`, for a finite set `Γ`, to a finite-energy curve `v`
that is asymptotic to `P` at `∞`, has `∫ v*dλ > 0`, and whose punctures in `Γ` are negative and asymptotic
to orbits of period at most `C`. -/
theorem exists_rescaled_limit_of_tendsto_trivialCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n))
    (hE : ∀ n, energy H (ball 0 1) (u n) ≤ ENNReal.ofReal C)
    (hconv : JHolomorphic.TendstoCInftyLocOn u (trivialCylinder P) (ball 0 1 \ {0})) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (z : ℕ → ℂ) (δ c : ℕ → ℝ) (Γ : Finset ℂ) (v : ℂ → V 1),
      Tendsto z atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 < δ n) ∧
      JHolomorphic.TendstoCInftyLocOn (fun n w => shiftA (c n) (u (φ n)) (z n + δ n * w)) v
        (Γ : Set ℂ)ᶜ ∧
      IsFiniteEnergyCurve H J (Γ : Set ℂ)ᶜ v ∧ IsNondegenerateEnd H v cylInf P 1 ∧
      0 < dlambdaEnergy H (Γ : Set ℂ)ᶜ v ∧
      ∀ w ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt w) Q (-1) := by
  sorry

end FiniteEnergyPlane
