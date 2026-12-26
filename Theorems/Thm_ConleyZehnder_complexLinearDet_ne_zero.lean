import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt, proof of Corollary 12: for every symplectic `A`, the `ℂ`-linear part
`½(A - J₀AJ₀)` is invertible, i.e. `det_ℂ C_A ≠ 0`. -/
theorem complexLinearDet_ne_zero {n : ℕ} (A : Mat n) (hA : IsSymplectic A) :
    complexLinearDet A ≠ 0 := by sorry

end ConleyZehnder
