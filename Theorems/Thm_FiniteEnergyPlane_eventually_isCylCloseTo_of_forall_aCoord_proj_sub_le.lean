import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniform `C⁰` closeness of pseudoholomorphic planes implies uniform `C¹` closeness in cylindrical scale. Let
`J`, `Js k` be compatible structures with `J̃_{Js k} → J̃_J` in `C^∞_loc(V 1 \ {0})`. Let `u : ℂ → V 1 \ {0}` be a
`J̃`-holomorphic plane with `(1 + ‖z‖) |∇u(z)| ≤ C`, and let `f k : ℂ → V 1 \ {0}` be holomorphic for `J̃_{Js k}`. If
`aCoord H (f k z) - aCoord H (u z)` and `proj H (f k z) - proj H (u z)` tend to `0` uniformly in `z ∈ ℂ`, then for every
`ε > 0` the plane `f k` is `ε`-close to `u` in the sense of `IsCylCloseTo` for all large `k`. -/
theorem eventually_isCylCloseTo_of_forall_aCoord_proj_sub_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure H (Js k))
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (Js k)) (Jtilde H J) {y | y ≠ 0})
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (huJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (C : ℝ) (hC : ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C)
    (f : ℕ → ℂ → V 1) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf0 : ∀ k z, f k z ≠ 0)
    (hfJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (f k))
    (hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |aCoord H (f k z) - aCoord H (u z)| ≤ ε ∧
      ‖proj H (f k z) - proj H (u z)‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, IsCylCloseTo H ε (f k) u := by
  sorry

end FiniteEnergyPlane
