import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open Filter Topology

/-- Let `S = H⁻¹(1)` be strictly star-shaped, `y` a Reeb trajectory and `u₀ : ℂ → V 1` a `C¹` map with
`u₀ 0 = y t₀`, such that `D(proj ∘ u₀)(0) v` is never a multiple of the Reeb vector at `proj (u₀ 0)`
for `v ≠ 0`. Then `(s, z, t) ↦ e^{2s} u₀(z) - y(t)` has, at `(0, 0, t₀)`, a strict derivative that is a
linear isomorphism `ℝ × ℂ × ℝ ≃ V 1`, namely `(δs, δz, δt) ↦ 2δs u₀(0) + Du₀(0) δz - δt R(u₀(0))`. -/
theorem exists_equiv_hasStrictFDerivAt_exp_smul_sub (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u₀ : ℂ → V 1) (hu₀ : ContDiff ℝ 1 u₀) (y : ℝ → V 1)
    (hy : IsReebTrajectory H y) (t₀ : ℝ) (h0 : u₀ 0 = y t₀)
    (htr : ∀ v : ℂ, v ≠ 0 → ∀ c : ℝ,
      fderiv ℝ (fun z => proj H (u₀ z)) 0 v ≠ c • reeb H (proj H (u₀ 0))) :
    ∃ L : (ℝ × ℂ × ℝ) ≃L[ℝ] V 1,
      (∀ q : ℝ × ℂ × ℝ, L q = (2 * q.1) • u₀ 0 + fderiv ℝ u₀ 0 q.2.1 - q.2.2 • reeb H (u₀ 0)) ∧
      HasStrictFDerivAt (fun q : ℝ × ℂ × ℝ => Real.exp (2 * q.1) • u₀ q.2.1 - y q.2.2)
        (L : ℝ × ℂ × ℝ →L[ℝ] V 1) ((0 : ℝ), (0 : ℂ), t₀) := by
  sorry

end FiniteEnergyPlane
