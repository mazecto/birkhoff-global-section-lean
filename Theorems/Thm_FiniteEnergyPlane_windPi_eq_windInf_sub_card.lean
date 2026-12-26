import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer–Wysocki–Zehnder: Hryniewicz, Lemma 2.15 (Hryniewicz, Trans. AMS 2012, Lemma 3.19), for
`S = ℂ ∪ {∞}`. Let `u` be a finite-energy `J̃`-holomorphic curve on `ℂ \ Γ`, `Γ` finite, with a
positive puncture at `∞`, negative punctures at the points of `Γ`, all nondegenerate in the sense of
Definition 2.9, and with `π du` not identically zero. Then `wind_π(u)` and the asymptotic windings
are defined, and `wind_π(u) = wind_∞(u, ∞) - Σ_{z ∈ Γ} wind_∞(u, z) - χ(S²) + #(Γ ∪ {∞})`. -/
theorem windPi_eq_windInf_sub_card (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (↑Γ)ᶜ u) (Pinf : ReebOrbit H)
    (hinf : IsNondegenerateEnd H u cylInf Pinf 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H u (cylEndAt z) Pz (-1))
    (hne : ∃ z ∉ Γ, piDs H u z ≠ 0) :
    ∃ (kinf : ℤ) (kz : ℂ → ℤ) (kπ : ℤ), HasWindInfAt H u cylInf 1 kinf ∧
      (∀ z ∈ Γ, HasWindInfAt H u (cylEndAt z) (-1) (kz z)) ∧ HasWindPi H u Γ kπ ∧
      kπ = kinf - ∑ z ∈ Γ, kz z - 2 + (Γ.card + 1) := by
  sorry

end FiniteEnergyPlane
