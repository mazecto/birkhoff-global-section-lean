import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- Joint smoothness of the pointwise graph Cauchy–Riemann jet. Let `Φ : ℂ × ℂ → V 1` be smooth with
bijective derivative on an open set `W`, and let `(p, y) ↦ Jt p y` be smooth on `Λ × O` for an open
`O ⊆ V 1` containing `Φ(W)`. Then `(p, z, b, P, Q) ↦ graphDbarJet Φ (Jt p) Γ₀ z b P Q` is smooth on
the set where `(z, b) ∈ W` and `z ∉ Γ₀`. -/
theorem contDiffOn_graphDbarJet_param {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Φ : ℂ × ℂ → V 1) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hbij : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ q))
    (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ O))
    (hΦO : ∀ q ∈ W, Φ q ∈ O) (Γ₀ : Finset ℂ) :
    ContDiffOn ℝ ∞ (fun x : Λ × ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φ (Jt x.1) Γ₀ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | (x.2.1, x.2.2.1) ∈ W ∧ x.2.1 ∉ (Γ₀ : Set ℂ)} := by
  sorry

end FiniteEnergyPlane
