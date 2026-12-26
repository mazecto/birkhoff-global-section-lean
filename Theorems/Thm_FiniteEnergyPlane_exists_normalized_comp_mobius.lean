import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Normalization of embedded `J̃`-holomorphic disks along the characteristic leaves. Let `e` embed the disk of
radius `ρ > 1` into `S` with nicely elliptic point `z₀`, with all leaves of the closed unit disk issuing from `z₀`
and reaching the unit circle, and with `e*λ₀(i z) > 0` there. Let `w` be an embedded `J̃`-holomorphic disk whose
boundary loop lies in `e(A)`, `A` a subset of the closed unit disk, and winds once around `e z₀`. Then for some disk
automorphism `φ` the disk `w ∘ φ`, which has the same properties and the same image, has a boundary loop
`c` in `A` such that `c(0)`, `c(1/4)`, `c(1/2)` lie on the characteristic leaves through `1`, `i`, `-1`. -/
theorem exists_normalized_comp_mobius (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (A : Set ℂ) (hA : A ⊆ closedBall 0 1) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) :
    ∃ (a : ℂ) (α : ℝ) (φ : ℂ → ℂ) (c : ℝ → ℂ), ‖a‖ < 1 ∧
      (∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) ∧
      IsEmbeddedHoloDisk H J e z₀ A (fun z => w (φ z)) ∧
      (fun z => w (φ z)) '' closedBall 0 1 = w '' closedBall 0 1 ∧
      HasDiskBoundary e z₀ A (fun z => w (φ z)) c ∧
      SameLeaf e (c 0) 1 ∧ SameLeaf e (c (1 / 4)) Complex.I ∧ SameLeaf e (c (1 / 2)) (-1) := by
  sorry

end FiniteEnergyPlane
