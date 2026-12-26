import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Closeness in the symplectization coordinates gives uniform convergence. Let `S = H⁻¹(1)` be strictly
star-shaped with a compatible complex structure `J` on `ξ`, `K' ⊆ ℂ` compact and `u₀` continuous and
nonvanishing on `K'`. If `η k → 0` and, for all large `k`, `u k` does not vanish on `K'` and
`(aCoord, proj) ∘ u k` is `η k`-close to `(aCoord, proj) ∘ u₀` at every point of `K'`, then `u k → u₀`
uniformly on `K'`. -/
theorem tendstoUniformlyOn_of_dist_symplCoord_lt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (K' : Set ℂ) (hK' : IsCompact K')
    (u₀ : ℂ → V 1) (hu₀c : ContinuousOn u₀ K') (hu₀ne : ∀ w ∈ K', u₀ w ≠ 0) (u : ℕ → ℂ → V 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hclose : ∀ᶠ k in atTop, ∀ w ∈ K', u k w ≠ 0 ∧
      dist (symplCoord H (u k w)) (symplCoord H (u₀ w)) < η k) :
    TendstoUniformlyOn u u₀ atTop K' := by
  sorry

end FiniteEnergyPlane
