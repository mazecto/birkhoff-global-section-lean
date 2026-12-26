import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `P` be a periodic Reeb orbit on a strictly star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴` and let
`e : ℂ → S \ x(ℝ)` be a properly embedded plane transverse to the Reeb field which every Reeb
trajectory off `P` meets at positive and at negative times. There is a circle-valued phase function
`F` on `S \ x(ℝ)`: it is locally `exp (2πi g)` with `g` smooth and increasing along the Reeb field,
and `F = 1` exactly on the plane. At a point off the plane whose last and next crossing times are
`-a` and `b`, its value is given by an explicit function of `(a, b)`. -/
theorem exists_phase_function_of_global_section (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (e : ℂ → V 1)
    (he : ContDiff ℝ ∞ e) (hmem : ∀ z, H (e z) = 1 ∧ e z ∉ range P.x) (hinj : Function.Injective e)
    (himm : ∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z))
    (hprop : ∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K))
    (hret : ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
      (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) :
    ∃ F : V 1 → ℂ,
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x → ∀ a b : ℝ, 0 < a → 0 < b →
        y (-a) ∈ range e → y b ∈ range e → (∀ s, -a < s → s < b → y s ∉ range e) →
        F (y 0) = Complex.exp (((2 * Real.pi *
          (a / (2 * Real.sqrt (1 + a ^ 2)) * (1 - Real.smoothTransition (3 * a / (a + b) - 1)) +
            (1 - b / (2 * Real.sqrt (1 + b ^ 2))) * Real.smoothTransition (3 * a / (a + b) - 1)) : ℝ) : ℂ) *
          Complex.I) := by
  sorry

end FiniteEnergyPlane
