import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform convergence implies `C^∞` convergence on the closed disk. Let `J` be an almost complex structure on an
open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, with `K ⊆ U` compact and
`Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u ν` be maps of the closed unit disk `D` into `O`, `C¹` on
`D`, `J`-holomorphic on the open disk with `‖Du ν‖ ≤ C` there, mapping the unit circle into `f(K)`, and converging
uniformly on `D` to a map `v` with values in `O`. Then `v` is smooth on `D`, and for every `m` the `m`-th derivatives
of `u ν` within `D` converge uniformly on `D` to that of `v`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (u : ℕ → ℂ → E) (v : ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (closedBall 0 1) O)
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1, u ν z ∈ f '' K)
    (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C) (m : ℕ) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
    TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1))
      (iteratedFDerivWithin ℝ m v (closedBall 0 1)) atTop (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
