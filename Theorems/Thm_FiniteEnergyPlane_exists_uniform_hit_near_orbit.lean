import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), § 6.2; Hofer–Wysocki–Zehnder (Ann. of Math. 1998), § 5. Let `u`
be a fast finite-energy plane asymptotic to `P` at `∞`, where the Conley–Zehnder index of `P` is at
least `3`. There are an open set `W ⊇ x(ℝ)` and a time `L > 0` such that every Reeb trajectory `y`
with `y 0 ∈ W \ x(ℝ)` meets `proj H ∘ u` at some time in `(0, L]` and at some time in `[-L, 0)`. -/
theorem exists_uniform_hit_near_orbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ W : Set (V 1), IsOpen W ∧ Set.range P.x ⊆ W ∧ ∃ L > 0, ∀ y : ℝ → V 1,
      IsReebTrajectory H y → y 0 ∈ W → y 0 ∉ Set.range P.x →
        (∃ t ∈ Set.Ioc 0 L, y t ∈ Set.range (fun z => proj H (u z))) ∧
        (∃ t ∈ Set.Ico (-L) 0, y t ∈ Set.range (fun z => proj H (u z))) := by
  sorry

end FiniteEnergyPlane
