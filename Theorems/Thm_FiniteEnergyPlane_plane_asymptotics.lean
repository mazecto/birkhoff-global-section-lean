import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hofer 1993, Theorem 31 (p. 537). Let `u` be a nonconstant finite-energy `J̃`-holomorphic
plane, and `T > 0` its `dλ`-energy. Then `a(u(z)) → +∞` as `z → ∞`, the actions of the
counterclockwise loops `t ↦ u(R e^{2π i t})` tend to `T`, and for every `R_k → ∞` a subsequence of
the loops `t ↦ proj(u(R_k e^{2π i t}))` converges in `C^∞` to `t ↦ x(T t + c)` for a periodic Reeb
orbit `(x, T)`. -/
theorem plane_asymptotics {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (hnc : ∃ z₁ z₂, u z₁ ≠ u z₂) :
    0 < (dlambdaEnergy H Set.univ u).toReal ∧
      Tendsto (fun z => aCoord H (u z)) (cocompact ℂ) atTop ∧
      Tendsto (fun R => loopAction H u (ccwLoop R)) atTop
        (𝓝 (dlambdaEnergy H Set.univ u).toReal) ∧
      ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H,
        P.T = (dlambdaEnergy H Set.univ u).toReal ∧ ∃ c : ℝ,
          TendstoCInfty (fun k => loopInS H u (ccwLoop (R (φ k)))) (fun t => P.x (P.T * t + c)) := by
  sorry

end FiniteEnergyPlane
