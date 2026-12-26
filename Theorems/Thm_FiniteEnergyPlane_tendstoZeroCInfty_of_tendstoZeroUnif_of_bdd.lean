import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- If `f` is smooth on `(s₀, ∞) × ℝ`, tends to `0` uniformly in `t` as `s → +∞`, and each
derivative `D^m f` is bounded on some half-plane `s ≥ s₁`, then `f → 0` in `C^∞` on the end. -/
theorem tendstoZeroCInfty_of_tendstoZeroUnif_of_bdd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ)) (h0 : TendstoZeroUnif f)
    (hB : ∀ m : ℕ, ∃ B s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ B) :
    TendstoZeroCInfty f := by
  sorry

end FiniteEnergyPlane
