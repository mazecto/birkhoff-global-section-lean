import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Wendl, Lemma 9.9 (p. 158), cylinder case. A nonconstant finite-energy `J̃`-holomorphic
cylinder `u : ℂ \ {0} → V n \ {0}` with vanishing `dλ`-energy is a trivial cylinder: there are a
periodic Reeb orbit `P`, an integer `k ≠ 0` and `c ≠ 0` with `u(z) = F_P(c zᵏ)`. (The cylinder
`ℝ × S¹` is `ℂ \ {0}` by `e^{2π(s+it)}`; `F_P(w) = |w|^{T/π} x(T arg w / 2π)` in the coordinate
`y = e^{2a} x`.) -/
theorem eq_trivialCylinder_of_dlambdaEnergy_eq_zero {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J {z | z ≠ 0} u)
    (hnc : ∃ z₁ : ℂ, z₁ ≠ 0 ∧ ∃ z₂ : ℂ, z₂ ≠ 0 ∧ u z₁ ≠ u z₂)
    (hzero : dlambdaEnergy H {z | z ≠ 0} u = 0) :
    ∃ P : ReebOrbit H, ∃ k : ℤ, k ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → u z = trivialCylinder P (c * z ^ k) := by
  sorry

end FiniteEnergyPlane
