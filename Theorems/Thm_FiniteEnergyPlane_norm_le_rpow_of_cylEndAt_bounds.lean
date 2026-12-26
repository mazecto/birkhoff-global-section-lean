import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

/-- Transfer of bounds from cylindrical coordinates `ζ = z + e^{-2π(s+it)}` to the punctured disk.
Let `Θ : E → (E →L F)` and `u : ℂ → E` be differentiable on `B(z, r) \ {z}`, with
`π(ζ) = Θ(u ζ)(∂ₛu(ζ))` differentiable there. Let `U(s, t) = u(cylEndAt z s t)` and, for
`v ∈ {(1, 0), (0, 1)}`, `Ξ_v(q) = Θ(U q)(DU(q) v)`. If for `s ≥ S` each `Ξ_v` is differentiable and
`‖Ξ_v(s, t)‖, ‖DΞ_v(s, t)‖ ≤ C N(ζ) e^{-bs}` with `ζ = cylEndAt z s t`, then for some `δ > 0` and
`K`, at `0 < |ζ - z| < δ`: `‖π(ζ)‖ ≤ K N(ζ) |ζ - z|^(b/(2π) - 1)` and
`‖Dπ(ζ)‖ ≤ K N(ζ) |ζ - z|^(b/(2π) - 2)`. -/
theorem norm_le_rpow_of_cylEndAt_bounds {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℂ → E) (Θ : E → E →L[ℝ] F) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : ∀ ζ ∈ ball z r \ {z}, DifferentiableAt ℝ u ζ)
    (hπ : ∀ ζ ∈ ball z r \ {z},
      DifferentiableAt ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ)
    (N : ℂ → ℝ) (b C S : ℝ)
    (hcyl : ∀ v ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), ∀ s ≥ S, ∀ t : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t) ∧
      ‖Θ (u (cylEndAt z s t))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) (s, t) v)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => Θ (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t)‖ ≤
          C * N (cylEndAt z s t) * Real.exp (-(b * s))) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖Θ (u ζ) (fderiv ℝ u ζ 1)‖ ≤ K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 1) ∧
      ‖fderiv ℝ (fun ζ' => Θ (u ζ') (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * N ζ * ‖ζ - z‖ ^ (b / (2 * π) - 2) := by
  sorry

end FiniteEnergyPlane
