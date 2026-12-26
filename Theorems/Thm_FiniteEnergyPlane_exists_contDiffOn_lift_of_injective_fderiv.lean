import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Lifting a curve through a map with injective derivative between spaces of equal finite
dimension. Let `f : E → F` be `C^n` (`n ≥ 1`) on an open set `O`, `a ∈ O` with `Df(a)` injective,
and `g : ℝ → F` a `C^n` curve on `(t₀ - δ, t₀ + δ)` with `g t₀ = f a`. Then for some `ε > 0` there
is a `C^n` curve `c` on `(t₀ - ε, t₀ + ε)` with `c t₀ = a`, `c t ∈ O` and `f (c t) = g t`. -/
theorem exists_contDiffOn_lift_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {n : ℕ}
    (hn : 1 ≤ n) {O : Set E} (hO : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ n f O) {a : E}
    (ha : a ∈ O) (hinj : Function.Injective (fderiv ℝ f a)) {g : ℝ → F} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ n g (ball t₀ δ)) (hga : g t₀ = f a) :
    ∃ ε > 0, ∃ c : ℝ → E, ContDiffOn ℝ n c (ball t₀ ε) ∧ c t₀ = a ∧
      ∀ t ∈ ball t₀ ε, c t ∈ O ∧ f (c t) = g t := by
  sorry

end FiniteEnergyPlane
