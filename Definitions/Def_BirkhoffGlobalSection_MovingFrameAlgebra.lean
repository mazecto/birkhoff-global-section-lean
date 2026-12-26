

import Definitions.Def_HryniewiczCriterion_GraphAngle
import Mathlib.Analysis.Complex.Polynomial.Basic

open Complex

namespace HryniewiczCriterion

noncomputable section

def omegaMat : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]


def cA (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(g 0 0 + g 1 1) / 2, (g 1 0 - g 0 1) / 2⟩, ⟨(g 0 2 + g 1 3) / 2, (g 1 2 - g 0 3) / 2⟩;
     ⟨(g 2 0 + g 3 1) / 2, (g 3 0 - g 2 1) / 2⟩, ⟨(g 2 2 + g 3 3) / 2, (g 3 2 - g 2 3) / 2⟩]

/-- The anti-linear part `C` (`g z = A z + C z̄`). -/

def cC (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(g 0 0 - g 1 1) / 2, (g 1 0 + g 0 1) / 2⟩, ⟨(g 0 2 - g 1 3) / 2, (g 1 2 + g 0 3) / 2⟩;
     ⟨(g 2 0 - g 3 1) / 2, (g 3 0 + g 2 1) / 2⟩, ⟨(g 2 2 - g 3 3) / 2, (g 3 2 + g 2 3) / 2⟩]

/-- The complex conjugate `C̄` of the anti-linear part. -/

def cCb (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨(g 0 0 - g 1 1) / 2, -((g 1 0 + g 0 1) / 2)⟩, ⟨(g 0 2 - g 1 3) / 2, -((g 1 2 + g 0 3) / 2)⟩;
     ⟨(g 2 0 - g 3 1) / 2, -((g 3 0 + g 2 1) / 2)⟩, ⟨(g 2 2 - g 3 3) / 2, -((g 3 2 + g 2 3) / 2)⟩]

/-- `d(g) = det_ℂ (cA g)`. -/

def cdet (g : Matrix (Fin 4) (Fin 4) ℝ) : ℂ := (cA g).det


def nsq (v : Fin 2 → ℂ) : ℝ := normSq (v 0) + normSq (v 1)


def polarC (m : Matrix (Fin 2) (Fin 2) ℝ) : ℂ := ⟨(m 0 0 + m 1 1) / 2, (m 1 0 - m 0 1) / 2⟩


end

end HryniewiczCriterion
