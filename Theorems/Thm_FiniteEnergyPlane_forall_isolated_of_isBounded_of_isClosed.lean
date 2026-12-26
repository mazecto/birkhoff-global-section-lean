import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Intersections of two immersed finite-energy `J̃`-holomorphic planes `u, v : ℂ → ℝ⁴` inside an
open set `O ⊆ ℂ × ℂ`: if the set of pairs `(z, w) ∈ O` with `u z = v w` is closed and bounded,
then each such pair is isolated, i.e. it is the only pair with `u z = v w` in some product of
balls around it. -/
theorem forall_isolated_of_isBounded_of_isClosed (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u v : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (hv : IsFiniteEnergyCurve H J Set.univ v)
    (hui : ∀ z, Function.Injective (fderiv ℝ u z)) (hvi : ∀ w, Function.Injective (fderiv ℝ v w))
    (O : Set (ℂ × ℂ)) (hO : IsOpen O)
    (hcl : IsClosed {p : ℂ × ℂ | p ∈ O ∧ u p.1 = v p.2})
    (hbd : Bornology.IsBounded {p : ℂ × ℂ | p ∈ O ∧ u p.1 = v p.2})
    (p : ℂ × ℂ) (hp : p ∈ O) (hpe : u p.1 = v p.2) :
    ∃ ε > 0, ∀ z ∈ ball p.1 ε, ∀ w ∈ ball p.2 ε, u z = v w → z = p.1 ∧ w = p.2 := by
  sorry

end FiniteEnergyPlane
