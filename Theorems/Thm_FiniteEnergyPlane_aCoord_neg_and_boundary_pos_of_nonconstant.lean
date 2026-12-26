import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1995), Lemma 2.2, for disks with boundary on the level set. Let `u` be
smooth on the closed unit disk, avoiding `0`, `J̃`-holomorphic in the interior, nonconstant on the open
disk, and mapping the unit circle into `S = H⁻¹(1)`. Then `a = aCoord ∘ u` is negative in the open
disk, and the boundary loop `t ↦ u(e^{2πit})` is positively transverse to `ξ`: `λ₀(u)(∂ₜ u) > 0`. -/
theorem aCoord_neg_and_boundary_pos_of_nonconstant (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hsm0 : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol0 : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hSu : ∀ z ∈ sphere (0 : ℂ) 1, H (u z) = 1)
    (hncu : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    (∀ z ∈ ball (0 : ℂ) 1, aCoord H (u z) < 0) ∧
      ∀ t : ℝ, 0 < liouville (u (ccwLoop 1 t)) (deriv (fun s => u (ccwLoop 1 s)) t) := by
  sorry

end FiniteEnergyPlane
