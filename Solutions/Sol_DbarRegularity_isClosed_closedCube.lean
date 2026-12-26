import Definitions.Def_DbarRegularity_Setting
import Theorems.Thm_DbarRegularity_closedCube_eq_preimage



namespace DbarRegularity

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal

theorem isClosed_closedCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) := by
  rw [closedCube_eq_preimage]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

end DbarRegularity

open DbarRegularity

theorem solution {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    IsClosed (closedCube a s) :=
  isClosed_closedCube a s
