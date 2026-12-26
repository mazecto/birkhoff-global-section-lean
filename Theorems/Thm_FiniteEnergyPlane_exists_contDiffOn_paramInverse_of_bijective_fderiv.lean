import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

/-- Smooth inverse of a family of maps `v ↦ Θ (x, v)` with `Θ (x, 0) = x`, uniformly for `x` in a
compact set. Let `E`, `F` be finite-dimensional real normed spaces, `Θ : E × F → E` smooth, `S ⊆ E`
compact and `N ⊇ S` open with `Θ (x, 0) = x` for `x ∈ N`, and suppose the derivative of `v ↦ Θ (x, v)`
at `0` is bijective for every `x ∈ S`. Then there are `r, η > 0`, `L ≥ 0`, an open `W ⊆ E × E` and
`ψ : E × E → F` smooth on `W` such that for `x ∈ S` and `‖y - x‖ < η`: `(x, y) ∈ W`,
`Θ (x, ψ (x, y)) = y`, `‖ψ (x, y)‖ ≤ L ‖y - x‖` and `‖Dψ (x, y) (a, b)‖ ≤ L (‖y - x‖ ‖a‖ + ‖b - a‖)`;
and `ψ (x, Θ (x, v)) = v` for `x ∈ S` and `‖v‖ < r`. -/
theorem exists_contDiffOn_paramInverse_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Θ : E × F → E) (hΘ : ContDiff ℝ ∞ Θ) (S : Set E) (hS : IsCompact S)
    (N : Set E) (hN : IsOpen N) (hSN : S ⊆ N) (hΘ0 : ∀ x ∈ N, Θ (x, 0) = x)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ (fun v => Θ (x, v)) 0)) :
    ∃ (r η L : ℝ) (ψ : E × E → F) (W : Set (E × E)), 0 < r ∧ 0 < η ∧ 0 ≤ L ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧
      (∀ x ∈ S, ∀ y : E, ‖y - x‖ < η → (x, y) ∈ W ∧ Θ (x, ψ (x, y)) = y ∧
        ‖ψ (x, y)‖ ≤ L * ‖y - x‖ ∧
        ∀ a b : E, ‖fderiv ℝ ψ (x, y) (a, b)‖ ≤ L * (‖y - x‖ * ‖a‖ + ‖b - a‖)) ∧
      ∀ x ∈ S, ∀ v : F, ‖v‖ < r → ψ (x, Θ (x, v)) = v := by
  sorry

end FiniteEnergyPlane
