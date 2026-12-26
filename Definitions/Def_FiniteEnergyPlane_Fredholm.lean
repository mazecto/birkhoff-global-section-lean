import Definitions.Def_FiniteEnergyPlane_Compactness

/-!
# Embedded fast finite-energy planes and translations in the symplectization

U. Hryniewicz, *Fast finite-energy planes in symplectizations and applications*, Trans. AMS 364
(2012), § 2 ((8), (10), Theorem 2.3) and § 6. Everything is in the setting of
`FiniteEnergyPlane_Setting`, `FiniteEnergyPlane_Asymptotics`, `FiniteEnergyPlane_Winding` and
`FiniteEnergyPlane_Compactness` for `n = 1`: `S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly star-shaped, and the
symplectization `ℝ × S` is `V 1 \ {0}` with `y = e^{2 aCoord y} • proj y`.

Conventions.
* A plane `ũ = (a, u) : ℂ → ℝ × S` is a map `u : ℂ → V 1`; its `S`-component is `proj H ∘ u`.
* The translation `c · ũ = (a + c, u)` of Hryniewicz, Remark 3.10, is `y ↦ e^{2c} • y` in `V 1`.
-/

namespace FiniteEnergyPlane

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `u : ℂ → V n` is an embedded plane: `u` is injective and its derivative is injective at every
point. -/
def IsEmbeddedPlane {n : ℕ} (u : ℂ → V n) : Prop :=
  Function.Injective u ∧ ∀ z, Function.Injective (fderiv ℝ u z)

/-- Hryniewicz, Remark 3.10: the translation `c · u` of `u` in the `ℝ`-direction of the
symplectization, `(c · u)(z) = e^{2c} • u(z)`. It adds `c` to `aCoord H ∘ u` and leaves
`proj H ∘ u` unchanged. -/
def shiftA {n : ℕ} (c : ℝ) (u : ℂ → V n) : ℂ → V n := fun z => Real.exp (2 * c) • u z

/-- Hryniewicz (2012), (8): the set `Λ(K, P)` of embedded planes in `Θ(K, P)`. -/
def embeddedFastPlaneSet (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H)
    (K : Set (V 1)) (γ : ℝ) : Set (ℂ → V 1) :=
  {u | u ∈ fastPlaneSet H J P K γ ∧ IsEmbeddedPlane u}

end

end FiniteEnergyPlane
