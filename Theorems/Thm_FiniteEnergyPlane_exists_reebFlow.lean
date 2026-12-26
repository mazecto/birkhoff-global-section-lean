import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- A global smooth flow extending the Reeb flow of a strictly star-shaped level `S = H⁻¹(1)`:
there is a jointly smooth one-parameter group `Φ` of maps of `V n` with injective differentials
which preserves `H`, and which at every point `x ∈ S` moves along the Reeb field, maps `R(x)` to
`R(Φₜ x)` under its differential, and preserves `λ₀` on `ker dH(x)`. -/
theorem exists_reebFlow {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ∃ Φ : ℝ → V n → V n, ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧ (∀ t x, H (Φ t x) = H x) ∧
      ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
        fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) ∧
        ∀ v, fderiv ℝ H x v = 0 → liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  sorry

end FiniteEnergyPlane
