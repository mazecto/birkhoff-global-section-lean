import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Continuous dependence of all derivatives in a family of holomorphic disks. Let `J` be an almost
complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open
`U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u τ`,
`τ ∈ I`, be a family of maps of the closed unit disk `D` into `O`, `C¹` on `D`, `J`-holomorphic on the
open disk and mapping the unit circle into `f(K)`, such that `u` and its `z`-derivative within `D` are
continuous on `I × D`. Then the `z`-derivatives within `D` of every order are continuous on `I × D`. -/
theorem continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [PseudoMetricSpace P]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set P) (u : P × ℂ → E) (hu : ContinuousOn u (I ×ˢ closedBall 0 1))
    (hu1 : ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => u (τ, z)) (closedBall 0 1))
    (hu' : ContinuousOn (fun p : P × ℂ => fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1))
    (hmaps : Set.MapsTo u (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => u (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, u (τ, z) ∈ f '' K) (a : ℕ) :
    ContinuousOn (fun p : P × ℂ =>
      iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
