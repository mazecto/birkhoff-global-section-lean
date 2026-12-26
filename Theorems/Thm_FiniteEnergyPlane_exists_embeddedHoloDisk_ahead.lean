import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Embedded `J̃`-holomorphic disks can be moved outward. Let `e` embed the disk of radius `ρ > 1` into `S` with
nicely elliptic point `z₀`, with all leaves of the closed unit disk issuing from `z₀` and reaching the unit circle,
and with `e*λ₀(i z) > 0` there. Let `v` be an embedded `J̃`-holomorphic disk with boundary loop `e ∘ c`, `c` in the
open unit disk and winding once around `z₀`, and disjoint from `ℝ × x(ℝ)` for a periodic Reeb orbit `P = (x, T)`. Then there is
a disk `v'` with the same properties and boundary loop `e ∘ c'` such that every point `c'(t)` is
reached from some point `c(t₀)` in positive time along the characteristic field, inside the closed unit disk. -/
theorem exists_embeddedHoloDisk_ahead (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (v : ℂ → V 1) (hv : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 1) v c)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (v z) ∉ range P.x) :
    ∃ (v' : ℂ → V 1) (c' : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v' ∧
      HasDiskBoundary e z₀ (ball 0 1) v' c' ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, proj H (v' z) ∉ range P.x) ∧
      ∀ t, ∃ (t₀ s : ℝ) (σ : ℝ → ℂ), 0 < s ∧ σ 0 = c t₀ ∧ σ s = c' t ∧
        ∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ := by
  sorry

end FiniteEnergyPlane
