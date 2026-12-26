import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Uniform bounds for all derivatives near a boundary point. Let `J` be an almost complex structure on an open
set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`,
`J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u ν` be maps of the closed unit disk `D` into `O`, `C¹` on `D`,
`J`-holomorphic on the open disk with `‖Du ν‖ ≤ C` there, mapping the unit circle into `f(K)`, and converging
uniformly on `D` to a continuous map `v` with values in `O`. Then every `z₀` with `|z₀| = 1` has a neighbourhood in `D`
on which, for each `m`, the `m`-th derivatives of `u ν` within `D` are bounded uniformly in all large `ν`. -/
theorem exists_bound_iteratedFDerivWithin_near_totallyReal_boundary {E F : Type*}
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
    (hv : ContinuousOn v (closedBall 0 1)) (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) :
    ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r →
      ‖iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
