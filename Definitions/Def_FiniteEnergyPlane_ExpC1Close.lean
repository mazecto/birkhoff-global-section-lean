import Definitions.Def_FiniteEnergyPlane_SpanningDisk

/-!
# `C¹` closeness of punctured disks with exponential control on the ends

Setting of `FiniteEnergyPlane_SpanningDisk` for `n = 1`: `S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly star-shaped,
and the symplectization `ℝ × S` is `V 1 \ {0}` with `y = e^{2 aCoord y} • proj y`. A punctured disk is
a map `u : ℂ → V 1` used on the closed unit disk minus a finite set `Γ` of punctures, and the end of
`u` at `z ∈ Γ` is read in the cylindrical coordinates `(s, t) ↦ cylEndAt z s t = z + e^{-2π(s+it)}`.
-/

namespace FiniteEnergyPlane

open Metric

noncomputable section

/-- The symplectization coordinates `(aCoord H y, proj H y) ∈ ℝ × V 1` of `y`. -/
def symplCoord (H : V 1 → ℝ) (y : V 1) : ℝ × V 1 := (aCoord H y, proj H y)

/-- The end of `u` at `z` in cylindrical coordinates: `(s, t) ↦ symplCoord H (u (cylEndAt z s t))`. -/
def endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) : ℝ × V 1 :=
  symplCoord H (u (cylEndAt z q.1 q.2))

/-- `(Γ, u)` is `η`-close to `(Γ₀, u₀)` in `C¹` with exponential rate `α` on the ends of radius `2r`:
there is a bijection `σ : Γ ≃ Γ₀` moving each puncture by less than `η` such that
* at every point `z` of the closed unit disk at distance at least `r` from `Γ ∪ Γ₀`, the symplectization
  coordinates of `u` and `u₀` and their first derivatives (within the closed disk) differ by less
  than `η`;
* at each `z ∈ Γ`, for some shift `c` of the cylindrical coordinates, the end of `u` at `z` and the
  end of `u₀` at `σ z` shifted by `c` and their first derivatives differ by at most `η e^{-α s}` at
  every `(s, t)` with `e^{-2πs} < 2r`. -/
def IsExpC1Close (H : V 1 → ℝ) (r α η : ℝ) (Γ : Finset ℂ) (u : ℂ → V 1) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) : Prop :=
  ∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
      dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < η ∧
        ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
            fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < η) ∧
    ∀ z : Γ, ∃ c : ℝ × ℝ, ∀ q : ℝ × ℝ, Real.exp (-(2 * Real.pi * q.1)) < 2 * r →
      dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ η * Real.exp (-(α * q.1)) ∧
        ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
          η * Real.exp (-(α * q.1))

end

end FiniteEnergyPlane
