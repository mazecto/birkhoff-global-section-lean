import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- On a strictly star-shaped level `S ⊆ ℝ⁴` with a compatible complex structure `J` on `ξ`, there is
a field of linear maps `Z(x) : ℝ² → ℝ⁴`, smooth on an open neighbourhood of `S`, such that for
`x ∈ S` the map `Z(x)` is onto `ξ_x`, `J Z = Z J₀` and `ω₀(Z a, Z b) = ⟨J₀ a, b⟩`. The field is
homotopic to the global frame `Z₁, Z₂` of `ξ`: for every loop `γ` in `S`, the loop
`t ↦ Z(γ(t)) ζ(t)` has the same winding number in the global frame as `ζ` has in `ℝ² = ℂ`. -/
theorem exists_unitary_xiField_hasLoopWind_iff (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (U : Set (V 1)) (Z : V 1 → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1),
      IsOpen U ∧ energySurface H ⊆ U ∧ ContDiffOn ℝ ∞ Z U ∧
      (∀ x ∈ energySurface H, (∀ a, IsInXi H x (Z x a)) ∧
        (∀ v, IsInXi H x v → ∃ a, Z x a = v) ∧
        (∀ a, J x (Z x a) = Z x (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) a)) ∧
        ∀ a b, omega0 (Z x a) (Z x b) =
          inner ℝ (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1) a) b) ∧
      ∀ γ : ℝ → V 1, Continuous γ → Function.Periodic γ 1 → (∀ t, γ t ∈ energySurface H) →
        ∀ ζ : ℝ → CauchyRiemannIndex.Vec 1, Continuous ζ → Function.Periodic ζ 1 →
          (∀ t : ℝ, ζ t ≠ 0) → ∀ k : ℤ,
            (HasLoopWind (fun t => xiCoordC H (γ t) (Z (γ t) (ζ t))) k ↔
              HasLoopWind (fun t => vecToC (ζ t)) k) := by
  sorry

end FiniteEnergyPlane
