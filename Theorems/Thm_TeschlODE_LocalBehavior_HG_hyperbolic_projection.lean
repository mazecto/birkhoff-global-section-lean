import Mathlib
import Definitions.Def_TeschlODE_LocalBehavior_eigenvalues

namespace TeschlODE.LocalBehavior.HG

theorem hyperbolic_projection {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hhyp : ∀ z ∈ TeschlODE.LocalBehavior.eigenvalues A, z.re ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P * P = P ∧ P * A = A * P ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (t • A) * P) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (-t • A) * (1 - P)) Filter.atTop (nhds 0) := by sorry

end TeschlODE.LocalBehavior.HG
