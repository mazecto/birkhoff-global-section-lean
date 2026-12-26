import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Continuity of the radial scale in the level. Let `Hs k → H` in `C^1_loc`, all levels strictly star-shaped, and let `x ∈ S = H⁻¹(1)`.
Then, as `k → ∞` and `y → x` jointly, the radial scale `scaleToS (Hs k) y` tends to `1`, and its derivative at `y` tends to
`-dH(x) / dH(x) x`. -/
theorem tendsto_scaleToS_of_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m ≤ 1, ∀ K : Set (V n), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (x : V n) (hx : x ∈ energySurface H) :
    Tendsto (fun p : ℕ × V n => scaleToS (Hs p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 1) ∧
    Tendsto (fun p : ℕ × V n => fderiv ℝ (scaleToS (Hs p.1)) p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (-(fderiv ℝ H x x)⁻¹ • fderiv ℝ H x)) := by
  sorry

end FiniteEnergyPlane
