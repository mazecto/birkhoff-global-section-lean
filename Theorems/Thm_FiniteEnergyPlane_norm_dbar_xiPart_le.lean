import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u : ℂ → V n \ {0}` be a smooth `J̃`-holomorphic map and `w = proj ∘ u`. With
`π_w v = v - (dH(w) v / dH(w) w) w - λ₀(w)(v) R(w)`, the `ξ`-part `ζ = π_w ∂ₛw` satisfies near every
point a linear Cauchy–Riemann inequality `‖∂ₛζ + J̃(u) ∂ₜζ‖ ≤ M ‖ζ‖`. -/
theorem norm_dbar_xiPart_le {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u) (z₀ : ℂ) :
    let ζ : ℂ → V n := fun z =>
      let w := proj H (u z)
      let v := fderiv ℝ (fun z => proj H (u z)) z 1
      v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ z ∈ ball z₀ ρ,
      ‖fderiv ℝ ζ z 1 + Jtilde H J (u z) (fderiv ℝ ζ z Complex.I)‖ ≤ M * ‖ζ z‖ := by
  sorry

end FiniteEnergyPlane
