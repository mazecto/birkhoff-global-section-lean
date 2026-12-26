import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Theorems.Thm_FiniteEnergyPlane_norm_iteratedFDeriv_succ_le_of_halfPlane

section




namespace FiniteEnergyPlane

open scoped ContDiff

private theorem tendstoZeroCInfty_of_tendstoZeroUnif_of_bdd_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ)) (h0 : TendstoZeroUnif f)
    (hB : ∀ m : ℕ, ∃ B s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ B) :
    TendstoZeroCInfty f := by
  refine ⟨⟨s₀, hf⟩, ?_⟩
  intro m
  induction m with
  | zero =>
    intro ε hε
    obtain ⟨s₁, h⟩ := h0 ε hε
    exact ⟨s₁, fun s hs t => by simpa [norm_iteratedFDeriv_zero] using h s hs t⟩
  | succ j ih =>
    intro ε hε
    obtain ⟨B, sB, hBj⟩ := hB (j + 2)
    set B' := max B 1 with hB'
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set h := ε / (8 * B') with hh
    have hhpos : 0 < h := div_pos hε (by positivity)
    obtain ⟨sA, hA⟩ := ih (ε * h / 8) (by positivity)
    refine ⟨max (max sA sB) (s₀ + 1), fun s hs t => ?_⟩
    have hsA : sA ≤ s := le_trans (le_max_left _ _) (le_of_max_le_left hs)
    have hsB : sB ≤ s := le_trans (le_max_right _ _) (le_of_max_le_left hs)
    have hs0 : s₀ < s := by linarith [le_of_max_le_right hs]
    have key := norm_iteratedFDeriv_succ_le_of_halfPlane f s₀ hf j (s, t) hs0
      (ε * h / 8) B' h hhpos
      (by rintro ⟨q1, q2⟩ hq; exact hA q1 (hsA.trans hq) q2)
      (by
        rintro ⟨q1, q2⟩ hq
        exact (hBj q1 (hsB.trans hq) q2).trans (le_max_left _ _))
    refine key.trans ?_
    · have e1 : 2 * (ε * h / 8) / h = ε / 4 := by field_simp; ring
      have e2 : B' * h = ε / 8 := by rw [hh]; field_simp
      rw [e1, e2]; linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ)) (h0 : TendstoZeroUnif f)
    (hB : ∀ m : ℕ, ∃ B s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ B) :
    TendstoZeroCInfty f :=
  tendstoZeroCInfty_of_tendstoZeroUnif_of_bdd_aux f s₀ hf h0 hB

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- If `f` is smooth on `(s₀, ∞) × ℝ`, tends to `0` uniformly in `t` as `s → +∞`, and each
derivative `D^m f` is bounded on some half-plane `s ≥ s₁`, then `f → 0` in `C^∞` on the end. -/
theorem tendstoZeroCInfty_of_tendstoZeroUnif_of_bdd {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (s₀ : ℝ)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi s₀ ×ˢ Set.univ)) (h0 : TendstoZeroUnif f)
    (hB : ∀ m : ℕ, ∃ B s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ‖iteratedFDeriv ℝ m f (s, t)‖ ≤ B) :
    TendstoZeroCInfty f := by
  first
  | exact _root_.solution f s₀ hf h0 hB
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
