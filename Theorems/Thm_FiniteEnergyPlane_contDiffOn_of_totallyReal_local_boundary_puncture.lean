import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Removable boundary puncture with totally real boundary values, local form. Let `J` be a smooth almost
complex structure on an open set `O ⊆ E`, and let `f : F → E` be smooth and injective with injective derivative
on an open set `U ⊆ F`. Let `K ⊆ U` be compact, with `T = Df(y)(F)` and `J(f y) T` complementary for every
`y ∈ K`. Let `r > 0` and let `v` be continuous on `D ∩ B_r(1)` (`D` the closed unit disk) with values in `O`,
smooth on `(D ∩ B_r(1)) \ {1}`, `J`-holomorphic on the open disk within distance `r` of `1`, with
`v(z) ∈ f(K)` for `|z| = 1, |z - 1| < r`, finite `∫ |Dv|²` on the open disk within distance `r` of `1`, and
`|z - 1| · ‖Dv(z)‖` bounded for interior `z` near `1`. Then `v` is smooth on `D ∩ B_s(1)` for some `s > 0`. -/
theorem contDiffOn_of_totallyReal_local_boundary_puncture {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (r : ℝ) (hr : 0 < r) (v : ℂ → E) (hvc : ContinuousOn v (closedBall 0 1 ∩ ball 1 r))
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 ∩ ball 1 r) v)
    (hmaps : Set.MapsTo v (closedBall 0 1 ∩ ball 1 r) O)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, v z ∈ f '' K)
    (hE : ∫⁻ z in ball (0 : ℂ) 1 ∩ ball 1 r, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ v (closedBall 0 1 ∩ ball 1 s) := by
  sorry

end FiniteEnergyPlane
