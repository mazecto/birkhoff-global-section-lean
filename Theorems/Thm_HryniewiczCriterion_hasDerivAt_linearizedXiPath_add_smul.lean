import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder

open Filter Topology Set
open scoped ContDiff

namespace HryniewiczCriterion

/-- Let `g` be critical along a periodic orbit `P` of `H` that stays a periodic orbit of `H + ε g` for every `ε`.
The linearized return map `M(ε)` on `ξ` satisfies `M' = M J K`, where `J = !![0, -1; 1, 0]` and `K` is the
matrix of the integral along the orbit of the Hessian of `g`, transported by the linearized flow. -/
theorem hasDerivAt_linearizedXiPath_add_smul (H g : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (hg : ContDiff ℝ ∞ g) (P : PeriodicOrbit H) (hpos : ∀ t, 0 < fderiv ℝ H (P.x t) (P.x t))
    (hg1 : ∀ t, fderiv ℝ g (P.x t) = 0)
    (Ps : ∀ ε : ℝ, PeriodicOrbit (fun y => H y + ε * g y)) (hx : ∀ ε, (Ps ε).x = P.x)
    (hT : ∀ ε, (Ps ε).T = P.T) (Y : ℝ → ℝ → (R4 →L[ℝ] R4))
    (hY : ∀ ε, IsLinearizedFlow (fun y => H y + ε * g y) (Ps ε).x (Y ε)) (ε₀ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun ε => linearizedXiPath (fun y => H y + ε * g y) (Ps ε) (Y ε) 1 i j)
      ((linearizedXiPath (fun y => H y + ε₀ * g y) (Ps ε₀) (Y ε₀) 1 * !![0, -1; 1, 0] *
        Matrix.of fun i j => ∫ t in (0 : ℝ)..P.T, fderiv ℝ (fderiv ℝ g) (P.x t)
          (Y ε₀ t (![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] i))
          (Y ε₀ t (![xiFrame1 H (P.x 0), xiFrame2 H (P.x 0)] j)) :
            Matrix (Fin 2) (Fin 2) ℝ) i j) ε₀ := by sorry

end HryniewiczCriterion
