import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For a strictly star-shaped `S = H⁻¹(1) ⊂ ℝ⁴` and a compatible complex structure `J` on `ξ` there are
smooth families, for `y ≠ 0`, of mutually inverse real-linear maps `Φ y : ℂ² → ℝ⁴` and
`Ψ y : ℝ⁴ → ℂ²` such that `Φ y` intertwines `i` with `J̃(y)`, and for `x ∈ S`
`Ψ x x = (1/2, 0)` and `Ψ x (R(x)) = (i, 0)`, where `R` is the Reeb field. -/
theorem exists_jtilde_complex_frame_reeb (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ∀ x ∈ energySurface H, Ψ x x = (1 / 2, 0) ∧ Ψ x (reeb H x) = (Complex.I, 0) := by
  sorry

end FiniteEnergyPlane
