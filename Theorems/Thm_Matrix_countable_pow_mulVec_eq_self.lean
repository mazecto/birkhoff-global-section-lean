import Mathlib

open Filter Topology Set
open scoped ContDiff

namespace Matrix

/-- Let `M(ε)` be a path in `SL(2, ℝ)` with `M' = M J K`, where `J = !![0, -1; 1, 0]` and `K(ε)` is symmetric
and positive definite. Then `M(ε)` has an iterate with a nonzero fixed vector for only countably many `ε`. -/
theorem countable_pow_mulVec_eq_self (M K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ ε, (M ε).det = 1) (hK : ∀ ε, (K ε).PosDef)
    (hM : ∀ (ε : ℝ) (i j : Fin 2), HasDerivAt (fun e => M e i j)
      ((M ε * !![0, -1; 1, 0] * K ε : Matrix (Fin 2) (Fin 2) ℝ) i j) ε) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (M ε ^ n).mulVec v = v}.Countable := by sorry

end Matrix
