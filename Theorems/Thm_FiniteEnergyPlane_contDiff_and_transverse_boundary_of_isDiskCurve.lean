import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `u` be a punctured `J̃`-holomorphic disk with boundary on the embedded spanning disk `e(B_ρ)`
with nicely elliptic point `z₀` (`IsDiskCurve`), whose derivative within the closed disk is injective at
every point of the unit circle. Let `c` be a boundary loop of `u`, i.e. `u(e^{2πit}) = e(c(t))`, winding
once around `z₀`. Then `c` is smooth and `1`-periodic, `c'(t) ≠ 0`, and the vector `De(c(t))(i c'(t))`,
tangent to the spanning disk, is not tangent to `u` at `e^{2πit}`. -/
theorem contDiff_and_transverse_boundary_of_isDiskCurve (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u)
    (himm : ∀ t : ℝ, Function.Injective (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)))
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ (ball 0 ρ) u c) :
    ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧ ∀ t : ℝ, deriv c t ≠ 0 ∧
      fderiv ℝ e (c t) (Complex.I * deriv c t) ∉
        Set.range (fderivWithin ℝ u (closedBall 0 1) (ccwLoop 1 t)) := by
  sorry

end FiniteEnergyPlane
