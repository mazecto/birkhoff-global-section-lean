import Definitions.Def_FiniteEnergyPlane_Winding

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A tubular neighbourhood of a prime periodic Reeb orbit `P = (x, T)` on a strictly star-shaped
level `S = H⁻¹(1) ⊂ ℝ⁴`, adapted to a frame `a, b` of the contact planes along `P`. There are
`c > 0` and a smooth map `Tb : ℝ × ℂ → S`, `1`-periodic in `t`, with
`Tb (t, w) = proj H (x(Tt) + Re w • a t + Im w • b t)` for `‖w‖ < c`, which on `‖w‖ < c` is an
immersion and is injective up to integer translations of `t`. Its differential at `(t, 0)` is
`(r, w) ↦ r T R(x(Tt)) + Re w • a t + Im w • b t`, and the images of the tubes `‖w‖ < ρ` are
neighbourhoods in `S` of the points of `P`. -/
theorem exists_adapted_tube (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (a b : ℝ → V 1) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha1 : ∀ t, a (t + 1) = a t) (hb1 : ∀ t, b (t + 1) = b t)
    (haξ : ∀ t, IsInXi H (P.x (P.T * t)) (a t)) (hbξ : ∀ t, IsInXi H (P.x (P.T * t)) (b t))
    (hab : ∀ t, 0 < omega0 (a t) (b t)) :
    ∃ (Tb : ℝ × ℂ → V 1) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ Tb ∧ (∀ q, H (Tb q) = 1) ∧
      (∀ t w, Tb (t + 1, w) = Tb (t, w)) ∧
      (∀ t w, ‖w‖ < c → Tb (t, w) = proj H (P.x (P.T * t) + (w.re • a t + w.im • b t))) ∧
      (∀ t, Tb (t, 0) = P.x (P.T * t)) ∧
      (∀ t w t' w', ‖w‖ < c → ‖w'‖ < c → Tb (t, w) = Tb (t', w') → w = w' ∧ ∃ n : ℤ, t' = t + n) ∧
      (∀ t w, ‖w‖ < c → Function.Injective (fderiv ℝ Tb (t, w))) ∧
      (∀ t r w, fderiv ℝ Tb (t, 0) (r, w) =
        (r * P.T) • reeb H (P.x (P.T * t)) + (w.re • a t + w.im • b t)) ∧
      ∀ y ∈ range P.x, ∀ ρ > 0, ∀ᶠ y' in 𝓝 y, H y' = 1 → ∃ t w, ‖w‖ < ρ ∧ y' = Tb (t, w) := by
  sorry

end FiniteEnergyPlane
