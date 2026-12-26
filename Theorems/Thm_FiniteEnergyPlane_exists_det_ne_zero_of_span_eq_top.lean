import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace FiniteEnergyPlane

/-- If a family `g : ι → (Fin n → K)` of vectors spans `Kⁿ`, then one can choose `n` members of it
whose `n × n` matrix has nonzero determinant. -/
theorem exists_det_ne_zero_of_span_eq_top {ι K : Type*} [Field K] {n : ℕ}
    (g : ι → Fin n → K) (hg : Submodule.span K (Set.range g) = ⊤) :
    ∃ e : Fin n → ι, (Matrix.of fun i j => g (e i) j).det ≠ 0 := by
  sorry

end FiniteEnergyPlane
