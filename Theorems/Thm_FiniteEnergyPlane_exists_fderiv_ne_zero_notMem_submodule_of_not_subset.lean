import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Regular points off a totally real subspace near a value of a disk map. Let `F` be a
finite-dimensional real normed space, `L ⊆ F` a linear subspace, and `J : F → (F →L F)` such that
for `y ∈ L` and `v ∈ L`, `J(y) v ∈ L` only if `v = 0`. Let `U ⊆ ℂ` be open, not containing the whole
closed unit disk `D`, and let `u` be `C¹` on `U ∩ D` with `∂ₜu = J(u) ∂ₛu` on `U ∩ D°`. Let `x` be a
value of `u` on `U ∩ D` whose fiber `(U ∩ D) ∩ u⁻¹{x}` is compact, and let `η > 0`. Then there is
`z ∈ U ∩ D°` with `‖u z - x‖ < η`, `Du(z) ≠ 0` and `u z ∉ L`. -/
theorem exists_fderiv_ne_zero_notMem_submodule_of_not_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (L : Submodule ℝ F)
    (htr : ∀ y ∈ L, ∀ v ∈ L, J y v ∈ L → v = 0) {U : Set ℂ} (hU : IsOpen U)
    (hD : ¬ closedBall (0 : ℂ) 1 ⊆ U) {u : ℂ → F} (hu : ContDiffOn ℝ 1 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    {x : F} (hx : x ∈ u '' (U ∩ closedBall 0 1))
    (hfib : IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' {x})) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ U ∩ ball 0 1, ‖u z - x‖ < η ∧ fderiv ℝ u z ≠ 0 ∧ u z ∉ L := by
  sorry

end FiniteEnergyPlane
