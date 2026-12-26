import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorems 17 and 18. Let `e` embed the disk of radius `ρ > 1` into `S` with exactly one
characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded `J̃`-holomorphic disk
with boundary loop in `e({|z| < r})`, `r < ρ`, winding once around `e z₀`. For every `l ≥ 1` there are `ε > 0` and a `C^l` family
`Φ` on `(-ε, ε) × D` of such disks with `Φ(0, ·) = u`, which is injective with injective derivative.
Moreover, if such disks `v_k` converge to `u` in `C^∞` on the closed disk, then for all large `k` the image
of `v_k` is the image of some `Φ(τ, ·)`. -/
theorem exists_local_disk_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z))) ∧
      Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
        Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p)) ∧
      ∀ v : ℕ → ℂ → V 1, (∀ k, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (v k)) →
        TendstoCInftyLocWithin v u (closedBall 0 1) ∅ →
        ∀ᶠ k in atTop, ∃ τ ∈ Set.Ioo (-ε) ε,
          v k '' closedBall 0 1 = (fun z => Φ (τ, z)) '' closedBall 0 1 := by
  sorry

end FiniteEnergyPlane
