import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- For every real `2n × 2n` matrix `A`, `4ⁿ · det_ℂ C_A` equals the determinant of the complex
`2n × 2n` matrix `(A + 1) - i J₀ (A - 1)`, where `A` and `J₀` are viewed as complex matrices. -/
theorem complexLinearDet_mul_four_pow {n : ℕ} (A : Mat n) :
    (4 : ℂ) ^ n * complexLinearDet A =
      ((A + 1).map (fun x : ℝ => (x : ℂ)) -
        Complex.I • (J₀ n * (A - 1)).map (fun x : ℝ => (x : ℂ))).det := by sorry

end ConleyZehnder
