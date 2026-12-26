import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Rescaling a finite-energy curve in the domain and translating it in the `ℝ`-direction. Let
`u` be a finite-energy `J̃`-holomorphic curve on an open `U ⊆ ℂ`, `z₀ ∈ ℂ`, `s > 0` and `c > 0`,
and put `v(w) = c • u(z₀ + s w)` on `W = {w | z₀ + s w ∈ U}`. Then `v` is a finite-energy
`J̃`-holomorphic curve on `W`, `a(v(w)) = a(u(z₀ + s w)) + (log c)/2`,
`|∇v(w)| = s |∇u(z₀ + s w)|` in the `ℝ`-invariant norm `gradNorm`, and for every measurable
`A ⊆ U` the Hofer energy and the `dλ`-energy of `v` on `{w | z₀ + s w ∈ A}` equal those of `u`
on `A`. -/
theorem rescale_isFiniteEnergyCurve {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (z₀ : ℂ) (s : ℝ) (hs : 0 < s) (c : ℝ)
    (hc : 0 < c) :
    IsFiniteEnergyCurve H J {w | z₀ + s • w ∈ U} (fun w => c • u (z₀ + s • w)) ∧
      (∀ w, z₀ + s • w ∈ U →
        aCoord H (c • u (z₀ + s • w)) = aCoord H (u (z₀ + s • w)) + Real.log c / 2) ∧
      (∀ w, z₀ + s • w ∈ U →
        gradNorm H (fun w => c • u (z₀ + s • w)) w = s * gradNorm H u (z₀ + s • w)) ∧
      ∀ A ⊆ U, MeasurableSet A →
        energy H {w | z₀ + s • w ∈ A} (fun w => c • u (z₀ + s • w)) = energy H A u ∧
          dlambdaEnergy H {w | z₀ + s • w ∈ A} (fun w => c • u (z₀ + s • w)) =
            dlambdaEnergy H A u := by
  sorry

end FiniteEnergyPlane
