import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- `det_ℂ C_{A ⋄ B} = det_ℂ C_A · det_ℂ C_B` and `ρ̂(A ⋄ B) = ρ̂(A) ρ̂(B)`. -/
theorem rhoHat_diamond {n' n'' : ℕ} (A : Mat n') (B : Mat n'') :
    complexLinearDet (diamond A B) = complexLinearDet A * complexLinearDet B ∧
      rhoHat (diamond A B) = rhoHat A * rhoHat B := by sorry

end ConleyZehnder
