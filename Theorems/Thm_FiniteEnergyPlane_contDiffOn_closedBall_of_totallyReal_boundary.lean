import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary regularity for pseudoholomorphic disks with totally real boundary values. Let `J` be a
smooth almost complex structure on an open set `O ⊆ E`, and let `f : F → E` be smooth and injective
with injective derivative on an open set `U ⊆ F`. Let `K ⊆ U` be compact, with `T = Df(y)(F)` and
`J(f y) T` complementary for every `y ∈ K`. Let `v` be `C¹` on the closed unit disk `D` (derivatives
within `D`) with values in `O`, `J`-holomorphic on the open disk, with `v(z) ∈ f(K)` for `|z| = 1`.
Then `v` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (v : ℂ → E) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) v)
    (hmaps : Set.MapsTo v (closedBall 0 1) O) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ f '' K) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
