import Definitions.Def_JHolomorphic_Setting
import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Uniform bounds near a boundary point for varying almost complex structures. Let `J_ν → J` in `C^∞_loc` be almost complex
structures on an open set `O ⊆ E`, `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, `K ⊆ U` compact with `f(K) ⊆ O` and
`Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `D` be the closed unit disk, `|z₀| = 1`, `δ > 0`, and let `u ν` be smooth on
`D ∩ B_δ(z₀)`, `J_ν`-holomorphic with `‖Du ν‖ ≤ C` in its interior, mapping the points of the unit circle in `B_δ(z₀)` into `f(K)`. Then for a
subsequence there is `r > 0` such that, for every `m`, the `m`-th derivatives within `D` are bounded on `{z ∈ D, |z - z₀| < r}`, uniformly. -/
theorem exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (hKO : f '' K ⊆ O)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖z - z₀‖ < r → ‖iteratedFDerivWithin ℝ m (u (φ ν)) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
