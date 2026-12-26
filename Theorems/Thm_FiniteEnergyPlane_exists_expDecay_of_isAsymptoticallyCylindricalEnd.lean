import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` be a finite-energy `J̃`-holomorphic curve on `D \ {0}` that is asymptotically
cylindrical over a nondegenerate periodic Reeb orbit `P` with sign `ε`, with constants `d, c`, in
the cylindrical coordinates `cylEnd` at the puncture. Then both `a(s, t) - εTs - d` and
`w(s, t) - x(εTt + c)` decay like `e^{-δs}` uniformly in `t`, for some `δ > 0`. -/
theorem exists_expDecay_of_isAsymptoticallyCylindricalEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (d c : ℝ)
    (ha : TendstoZeroCInfty (fun p : ℝ × ℝ => endA H u cylEnd p - ε * P.T * p.1 - d))
    (hw : TendstoZeroCInfty (fun p : ℝ × ℝ => endW H u cylEnd p - P.x (ε * P.T * p.2 + c))) :
    ∃ δ > 0, ∃ C s₀ : ℝ, ∀ s ≥ s₀, ∀ t : ℝ,
      |endA H u cylEnd (s, t) - ε * P.T * s - d| ≤ C * Real.exp (-(δ * s)) ∧
        ‖endW H u cylEnd (s, t) - P.x (ε * P.T * t + c)‖ ≤ C * Real.exp (-(δ * s)) := by
  sorry

end FiniteEnergyPlane
