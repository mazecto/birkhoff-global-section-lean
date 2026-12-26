import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Limits of a finite-energy plane along circles going to infinity (Hofer 1993, Thm. 31,
p. 537). Let `u` be a nonconstant finite-energy `J̃`-holomorphic plane with `dλ`-energy `T`, such
that `|z| · |∇u(z)|` (the `ℝ`-invariant norm `gradNorm`) is bounded on `ℂ`. For every sequence
`R_k → ∞` there are a subsequence `R_{k_j}`, a periodic Reeb orbit `P = (x, T)` and `c ∈ ℝ` such
that the loops `t ↦ proj(u(R_{k_j} e^{2π i t}))` converge in `C^∞` to `t ↦ x(T t + c)`, and for
every `L ∈ ℝ` the increments `a(u(e^{2πL} R_{k_j})) - a(u(R_{k_j}))` converge to `T L`. -/
theorem exists_subseq_cylinder_limit {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (hnc : ∃ z₁ z₂, u z₁ ≠ u z₂)
    (hG : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ * gradNorm H u z ≤ C) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ReebOrbit H,
      P.T = (dlambdaEnergy H Set.univ u).toReal ∧ ∃ c : ℝ,
        TendstoCInfty (fun j => loopInS H u (ccwLoop (R (φ j)))) (fun t => P.x (P.T * t + c)) ∧
        ∀ L : ℝ, Tendsto (fun j => aCoord H (u ((Real.exp (2 * π * L) * R (φ j) : ℝ) : ℂ)) -
          aCoord H (u ((R (φ j) : ℝ) : ℂ))) atTop (𝓝 (P.T * L)) := by
  sorry

end FiniteEnergyPlane
