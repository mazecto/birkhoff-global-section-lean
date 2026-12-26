import Definitions.Def_FiniteEnergyPlane_Compactness

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `S = H⁻¹(1)` be a strictly star-shaped level and `T > 0`, and suppose every periodic Reeb
orbit of period at most `T` is nondegenerate. Then these orbits form finitely many families: there
are orbits `Q₁, …, Q_N` of period at most `T` such that every periodic orbit of period at most `T`
is a time shift of some `Qᵢ` with the same period, and the normalized loops of distinct families
`t ↦ Qᵢ.x(Tᵢ t + c)` and `t ↦ Qⱼ.x(Tⱼ t + c')` stay `C⁰`-distance at least `δ > 0` apart for all
phases `c, c'`. (Hryniewicz, Trans. AMS 2012, (6) and § 4.4: finiteness of the orbits of bounded
period.) -/
theorem exists_reebOrbit_families_finite {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (T : ℝ) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ T → Q.IsNondegenerate) :
    ∃ (N : ℕ) (Q : Fin N → ReebOrbit H) (δ : ℝ), 0 < δ ∧ (∀ i, (Q i).T ≤ T) ∧
      (∀ R : ReebOrbit H, R.T ≤ T →
        ∃ i, (Q i).T = R.T ∧ ∃ c : ℝ, ∀ τ : ℝ, R.x τ = (Q i).x (τ + c)) ∧
      ∀ i j, i ≠ j → ∀ c c' : ℝ, ∃ t : ℝ,
        δ ≤ ‖(Q i).x ((Q i).T * t + c) - (Q j).x ((Q j).T * t + c')‖ := by
  sorry

end FiniteEnergyPlane
