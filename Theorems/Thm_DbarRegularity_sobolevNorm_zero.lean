import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

section




namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

private theorem sobolevNorm_zero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 := by
  unfold sobolevNorm
  refine Finset.sum_eq_zero fun i _ => ?_
  refine le_antisymm ?_ bot_le
  calc eLpNorm (iteratedFDeriv ℝ i (fun _ : ℂ => (0 : E))) p (volume.restrict U)
      ≤ eLpNorm (fun _ : ℂ => (0 : ℝ)) p (volume.restrict U) :=
        eLpNorm_mono fun z => by rw [iteratedFDeriv_zero_fun]; simp
    _ = 0 := eLpNorm_zero'

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 :=
  DbarRegularity.sobolevNorm_zero_aux k p U

end

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- The `W^{k,p}(U)` norm of the zero map vanishes. -/
theorem sobolevNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 := by
  first
  | exact _root_.solution k p U
  | (apply _root_.solution <;> assumption)

end DbarRegularity
