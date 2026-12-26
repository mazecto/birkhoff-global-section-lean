import Mathlib

namespace TeschlODE.LocalBehavior

/-- Teschl, §3.2 and §9.1, p. 253: the eigenvalues `α_j` of a real `n × n` matrix `A`, i.e. the
complex numbers `z` for which `A`, regarded as a complex matrix acting on `ℂⁿ`, has an eigenvector.
Equivalently, the (complex) roots of the characteristic polynomial of `A`. -/
def eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  {z | Module.End.HasEigenvalue (Matrix.toLin' (A.map (fun r : ℝ => (r : ℂ)))) z}

end TeschlODE.LocalBehavior
