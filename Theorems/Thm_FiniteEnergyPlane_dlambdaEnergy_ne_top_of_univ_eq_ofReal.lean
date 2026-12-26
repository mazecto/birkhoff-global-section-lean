import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib

section




/-! dλ-energy bookkeeping on discs. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem dlambdaEnergy_ne_top_of_univ_eq_ofReal_aux {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (T : ℝ)
    (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T) (s : Set ℂ) :
    dlambdaEnergy H s u ≠ ⊤ := by
  have h : dlambdaEnergy H s u ≤ dlambdaEnergy H Set.univ u :=
    lintegral_mono_set (Set.subset_univ _)
  exact ne_top_of_le_ne_top (by rw [htot]; exact ENNReal.ofReal_ne_top) h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (T : ℝ)
    (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T) (s : Set ℂ) :
    dlambdaEnergy H s u ≠ ⊤ :=
  FiniteEnergyPlane.dlambdaEnergy_ne_top_of_univ_eq_ofReal_aux H u T htot s

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If the total `dλ`-energy of `u : ℂ → V n` is finite, then so is its `dλ`-energy on every set. -/
theorem dlambdaEnergy_ne_top_of_univ_eq_ofReal {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (T : ℝ)
    (htot : dlambdaEnergy H Set.univ u = ENNReal.ofReal T) (s : Set ℂ) :
    dlambdaEnergy H s u ≠ ⊤ := by
  first
  | exact _root_.solution H u T htot s
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
