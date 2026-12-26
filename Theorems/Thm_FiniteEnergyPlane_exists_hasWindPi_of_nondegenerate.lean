import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, § 2.2.4 (14): let `u` be a finite-energy `J̃`-holomorphic curve on `ℂ \ Γ`, `Γ`
finite, whose puncture `∞` is positive and whose punctures in `Γ` are negative, all nondegenerate in
the sense of Definition 2.9, and suppose `π du` does not vanish identically. Then the zeros of
`π ∂ₛu` in `ℂ \ Γ` are isolated, each has local index at least `1`, and there are finitely many,
so `wind_π(u)` is defined and nonnegative. -/
theorem exists_hasWindPi_of_nondegenerate (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (↑Γ)ᶜ u) (Pinf : ReebOrbit H)
    (hinf : IsNondegenerateEnd H u cylInf Pinf 1)
    (hΓ : ∀ z ∈ Γ, ∃ Pz : ReebOrbit H, IsNondegenerateEnd H u (cylEndAt z) Pz (-1))
    (hne : ∃ z ∉ Γ, piDs H u z ≠ 0) :
    (∀ z ∉ Γ, piDs H u z = 0 → ∃ m : ℤ, 1 ≤ m ∧ HasZeroIndex (piDs H u) z m) ∧
      ∃ k : ℤ, 0 ≤ k ∧ HasWindPi H u Γ k := by
  sorry

end FiniteEnergyPlane
