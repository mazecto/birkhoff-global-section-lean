import Definitions.Def_FiniteEnergyPlane_OpenBook

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `P = (x, T)` be a prime periodic Reeb orbit of Conley–Zehnder index at least `3` on a strictly
star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴` such that every periodic orbit of period at most `T` is
nondegenerate, and let `P` be the binding of an open book by planes in the sense of
`IsPlaneOpenBook`, `l ≥ 1`. There are a smooth properly embedded plane `e : ℂ → S \ x(ℝ)`
transverse to the Reeb field which all Reeb trajectories off `P` meet in forward and backward time,
a circle-valued phase function `F` on `S \ x(ℝ)`, locally `exp (2πi g)` with `g` smooth and
increasing along the Reeb field, with `F = 1` exactly on `e(ℂ)`, and smooth collar coordinates
`C (θ, t, r)` around `P` in which `F = exp (2πiθ)` and the plane is `θ = 0`, parametrized as
`C (0, t, r) = e (r^κ exp (2πit))` with `κ < 0`. -/
theorem exists_global_section_with_standard_collar (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H) (hP : P.IsPrime)
    (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (l : ℕ) (hl : 1 ≤ l) (U : ℝ × ℂ → V 1) (hU : IsPlaneOpenBook H J P l U) :
    ∃ (e : ℂ → V 1) (F : V 1 → ℂ) (C : ℝ × ℝ × ℝ → V 1) (κ ε : ℝ),
      (ContDiff ℝ ∞ e ∧ (∀ z, H (e z) = 1 ∧ e z ∉ range P.x) ∧ Function.Injective e ∧
        (∀ z, Function.Injective (fderiv ℝ e z) ∧ reeb H (e z) ∉ range (fderiv ℝ e z)) ∧
        (∀ K, IsCompact K → Disjoint K (range P.x) → Bornology.IsBounded (e ⁻¹' K)) ∧
        ∀ y, IsReebTrajectory H y → y 0 ∉ range P.x →
          (∃ t > 0, y t ∈ range e) ∧ ∃ t < 0, y t ∈ range e) ∧
      (∀ y, H y = 1 → y ∉ range P.x → ∃ g : V 1 → ℝ, (∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ g y') ∧
        (∀ᶠ y' in 𝓝 y, H y' = 1 → F y' = Complex.exp (((2 * Real.pi * g y' : ℝ) : ℂ) * Complex.I)) ∧
        0 < fderiv ℝ g y (reeb H y)) ∧
      (∀ y, H y = 1 → y ∉ range P.x → (F y = 1 ↔ y ∈ range e)) ∧
      κ < 0 ∧
      0 < ε ∧
      ContDiff ℝ ∞ C ∧
      (∀ p, H (C p) = 1) ∧
      (∀ θ t r, C (θ + 1, t, r) = C (θ, t, r)) ∧
      (∀ θ t r, C (θ, t + 1, r) = C (θ, t, r)) ∧
      (∀ θ t, C (θ, t, 0) = P.x (P.T * t)) ∧
      (∀ θ t r, 0 < r → r ≤ ε → C (θ, t, r) ∉ range P.x) ∧
      (∀ θ t r, 0 < r → r ≤ ε → F (C (θ, t, r)) = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) ∧
      (∀ t r : ℝ, 0 < r → r ≤ ε → C (0, t, r) = e (((r ^ κ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))) ∧
      (∀ θ t r θ' t' r', 0 < r → r ≤ ε → 0 < r' → r' ≤ ε → C (θ, t, r) = C (θ', t', r') →
        r = r' ∧ (∃ n : ℤ, t' = t + n) ∧ ∃ m : ℤ, θ' = θ + m) ∧
      (∀ θ t r, 0 < r → r ≤ ε → Function.Injective (fderiv ℝ C (θ, t, r))) ∧
      (∀ θ t r, |r| ≤ ε → Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => C (θ, q.1, q.2)) (t, r))) ∧
      (∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 →
        y' ∈ range P.x ∨ ∃ θ t r, 0 < r ∧ r < ρ ∧ y' = C (θ, t, r)) := by
  sorry

end FiniteEnergyPlane
