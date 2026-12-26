import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A global complex frame of the symplectization `(V 1 \ {0}, J̃)`: a smooth family of real-linear
isomorphisms `Φ y : ℂ × ℂ → V 1` (with smooth inverses `Ψ y`) for `y ≠ 0`, complex linear for
`J̃(y)`. At points `x ∈ S`, on vectors `v` tangent to `S`, the first coordinate of `Ψ x v` is
`i λ₀(x) v`, and the second coordinate `ζ` determines the `ξ`-component of `v`:
`xiCoordC H x (piXi H x v) = Re ζ + Im ζ · σ x` with `σ` continuous on `S` and `Im σ > 0`. -/
theorem exists_jtilde_complex_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)) (σ : V 1 → ℂ),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ContinuousOn σ (energySurface H) ∧ (∀ x ∈ energySurface H, 0 < (σ x).im) ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, fderiv ℝ H x v = 0 →
        (Ψ x v).1 = Complex.I * (liouville x v : ℂ) ∧
        xiCoordC H x (piXi H x v) = ((Ψ x v).2.re : ℂ) + ((Ψ x v).2.im : ℂ) * σ x := by
  sorry

end FiniteEnergyPlane
