import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Normal form of a special spanning disk at its singular point (Hofer (1993), § 4; Hryniewicz
(2014), § 3.2). Let `e` be a special spanning disk for `P` with singular point `e z₀` and positive area
less than `C`, and let `U` be a neighbourhood of `z₀`. There is a special spanning disk `e'` with the same
singular point, equal to `e` off `U` and of positive area less than `C`, together with an
orientation-preserving smooth chart `φ` of a ball `ball 0 r` into the open unit disk with `φ 0 = z₀`, in
which the characteristic field of `e'` is the radial field `ζ ↦ c ζ` for some `c > 0`. -/
theorem exists_spanningDisk_charField_eq_smul_near_elliptic (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ)
    (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) (ball 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e' (φ ζ)) ζ = (c : ℂ) * ζ := by
  sorry

end FiniteEnergyPlane
