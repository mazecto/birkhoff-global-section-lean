import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `J̃`-adapted frame at the point `ρ x` of the trivial cylinder (`x ∈ S`, `ρ > 0`). Let `u` be
tangent to `S` at `x` with nonzero contact component `pu u = u - λ₀(x)(u) R(x)`, and `k ≠ 0`. The four
vectors `(2ρ) x`, `(ρ k) R(x)`, `ρ u`, `ρ J(x)(pu u)` are linearly independent, and `J̃(ρ x)` maps
their span to itself, acting on the last two coefficients `(s, t)` as multiplication by `i`
(`(s, t) ↦ (-t, s)`) modulo the first two vectors. -/
theorem jtilde_frame_of_mem_energySurface (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (x : V 1)
    (hx : x ∈ energySurface H) (u : V 1) (hu : fderiv ℝ H x u = 0) (hpu : piXi H x u ≠ 0)
    (ρ k : ℝ) (hρ : 0 < ρ) (hk : k ≠ 0) :
    (∀ α β s t : ℝ, α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
        t • (ρ • J x (piXi H x u)) = 0 → α = 0 ∧ β = 0 ∧ s = 0 ∧ t = 0) ∧
    ∀ α β s t : ℝ, ∃ α' β' : ℝ,
      Jtilde H J (ρ • x) (α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
          t • (ρ • J x (piXi H x u))) =
        α' • ((2 * ρ) • x) + β' • ((ρ * k) • reeb H x) + (-t) • (ρ • u) +
          s • (ρ • J x (piXi H x u)) := by
  sorry

end FiniteEnergyPlane
