import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib

section




namespace DbarRegularity

open MeasureTheory Filter Topology
open scoped ENNReal

private theorem sobolevNorm_congr_of_eqOn_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g := by
  unfold sobolevNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have h : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfg
  exact (h.iteratedFDeriv ℝ j).eq_of_nhds

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g :=
  sobolevNorm_congr_of_eqOn_aux k p U hU f g hfg

end

namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

/-- On an open set `U`, the `W^{k,p}(U)` norm only depends on the values on `U`: maps that agree on `U`
have the same `W^{k,p}(U)` norm. -/
theorem sobolevNorm_congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g := by
  first
  | exact _root_.solution k p U hU f g hfg
  | (apply _root_.solution <;> assumption)

end DbarRegularity
