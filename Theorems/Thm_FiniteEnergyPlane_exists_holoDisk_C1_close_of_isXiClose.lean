import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk
import Theorems.Thm_FiniteEnergyPlane_exists_holoDisk_C1_close_of_linearization_onto

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_holoDisk_C1_close_of_isXiClose_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_C1_close_of_linearization_onto H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
    (fun f hf => exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ f hf)
    δ hδ

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ :=
  exists_holoDisk_C1_close_of_isXiClose_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ δ hδ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), § 3; Hryniewicz (2014), Lemma 3.5. Let `e` embed the disk of radius `ρ > 1` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. For every `δ > 0` there are `k` and `ε > 0` such that for every compatible `J` that is `ε`-close
to `J₀` in `C^k` there is a map `u`, smooth on the closed unit disk and `J̃`-holomorphic on the open disk,
whose boundary loop is `t ↦ e (c t)` for a continuous loop `c` in the open unit disk, with `c` uniformly
`δ`-close to `c₀`, and with `u` and its derivative (within the closed disk) uniformly `δ`-close to `u₀`
and its derivative on the closed disk. -/
theorem exists_holoDisk_C1_close_of_isXiClose (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ (u : ℂ → V 1) (c : ℝ → ℂ), ContDiffOn ℝ ∞ u (closedBall 0 1) ∧
          JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧ Continuous c ∧
          (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ u (ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
          ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u₀ z‖ ≤ δ ∧
            ‖fderivWithin ℝ u (closedBall 0 1) z - fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  first
  | exact _root_.solution H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ δ hδ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
