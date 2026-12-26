import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 4.15. Let `u` be a finite-energy `J̃`-holomorphic curve on
`ℂ \ Γ`, `Γ` finite and nonempty, in the symplectization of `S ⊂ ℝ⁴`, with positive `dλ`-energy,
a positive puncture at `∞` and negative punctures at the points of `Γ`, all nondegenerate in the
sense of Definition 2.9, and with nondegenerate asymptotic limits at the points of `Γ`. If
`wind_∞(u, ∞) ≤ 1`, then the asymptotic limit at some point of `Γ` has Conley–Zehnder index less
than `3`. -/
theorem exists_not_isCZAtLeast_three_of_windInf_le_one (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (hΓne : Γ.Nonempty) (u : ℂ → V 1) (hu : IsFiniteEnergyCurve H J (↑Γ)ᶜ u)
    (Pinf : ReebOrbit H) (hinf : IsNondegenerateEnd H u cylInf Pinf 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, Pz.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Pz (-1))
    (hpos : dlambdaEnergy H (↑Γ)ᶜ u ≠ 0) (k : ℤ) (hk : HasWindInfAt H u cylInf 1 k)
    (hk1 : k ≤ 1) :
    ∃ z ∈ Γ, ∃ Pz : ReebOrbit H, Pz.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Pz (-1) ∧ ¬ Pz.IsCZAtLeast 3 := by
  sorry

end FiniteEnergyPlane
