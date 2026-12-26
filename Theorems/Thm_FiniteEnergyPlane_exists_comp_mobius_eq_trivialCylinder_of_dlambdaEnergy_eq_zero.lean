import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Lemma 3.4; Hryniewicz (2014), § 3.2. Let `e` be a special
spanning disk for the prime orbit `P`, and let `v` be a finite-energy punctured `J̃`-holomorphic disk with boundary
loop in `e` of the closed unit disk, winding once around `e z₀`, all of whose punctures are negative and
nondegenerate. If `∫ v*dλ = 0`, then `v` is the trivial half-cylinder over `P` up to an automorphism of the unit
disk: there are `|a| < 1` and `α ∈ ℝ` such that, with `φ(z) = e^{iα} (z - a) / (1 - ā z)`, the only puncture of `v`
is `φ(0) = -e^{iα} a`, and `v ∘ φ = trivialCylinder P` on the closed unit disk minus `0`. -/
theorem exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧ (Γ : Set ℂ) = {-(Complex.exp (α * Complex.I) * a)} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
        v (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) =
          trivialCylinder P z := by
  sorry

end FiniteEnergyPlane
