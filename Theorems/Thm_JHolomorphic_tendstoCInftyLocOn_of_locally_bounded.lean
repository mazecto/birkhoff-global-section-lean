import Definitions.Def_JHolomorphic_Setting
import Mathlib
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv
import Theorems.Thm_JHolomorphic_contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv

section




namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Local eventual bounds give bounds on compact sets for all indices. -/
private theorem b4_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (m : ℕ)
    (hb : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ m (f p.1) p.2‖ ≤ M)
    (K : Set X) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ M := by
  have h1 : ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ M := by
    refine hK.induction_on (p := fun S => ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ M)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM⟩
      exact ⟨M, hM.mono fun k hk x hx => hk x (hst hx)⟩
    · rintro s t ⟨M, hM⟩ ⟨M', hM'⟩
      refine ⟨max M M', ?_⟩
      filter_upwards [hM, hM'] with k h1 h2 x hx
      rcases hx with hx | hx
      · exact (h1 x hx).trans (le_max_left _ _)
      · exact (h2 x hx).trans (le_max_right _ _)
    · intro x hx
      obtain ⟨M, hM⟩ := hb x (hKU hx)
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hM
      refine ⟨B, mem_nhdsWithin_of_mem_nhds hB, M, ?_⟩
      filter_upwards [hA] with k hk y hy
      exact hAB (Set.mk_mem_prod hk hy)
  obtain ⟨M, hM⟩ := h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  have h2 : ∀ k, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C := fun k => by
    have h0 := (hf k).continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top) hU.uniqueDiffOn
    exact hK.exists_bound_of_continuousOn
      ((h0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m hU hx).symm)).mono hKU)
  choose C hC using h2
  refine ⟨max M (∑ k ∈ Finset.range N, |C k|), fun k x hx => ?_⟩
  by_cases hk : N ≤ k
  · exact (hN k hk x hx).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine ((hC k x hx).trans (le_abs_self _)).trans ?_
    exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (not_le.1 hk))

private theorem tendstoCInftyLocOn_of_locally_bounded_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (g : X → Y) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U)
    (hb : ∀ x ∈ U, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ m (f p.1) p.2‖ ≤ M)
    (hlim : ∀ x ∈ U, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoCInftyLocOn f g U := by
  intro K hKU hK m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  obtain ⟨φ, hφ, hφ2⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨ψ, hψ, G, hG⟩ := exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv hU (fun k => f (φ k))
    (fun k => hf _) (fun K hKU hK m => by
      obtain ⟨M, hM⟩ := b4_bound hU f hf m (fun x hx => hb x hx m) K hKU hK
      exact ⟨M, fun k => hM _⟩)
  have h1 := (contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv hU (fun k => f (φ (ψ k))) (fun k => hf _) g
    (fun x hx => (hlim x hx).comp ((hφ.comp hψ).tendsto_atTop)) G hG).2 m
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hG m) K hKU hK
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 h2 ε hε).exists
  refine hφ2 (ψ k) fun x hx => ?_
  rw [h1 (hKU hx)]
  exact hk x hx

end JHolomorphic

open JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem solution {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (g : X → Y) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U)
    (hb : ∀ x ∈ U, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ m (f p.1) p.2‖ ≤ M)
    (hlim : ∀ x ∈ U, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoCInftyLocOn f g U :=
  tendstoCInftyLocOn_of_locally_bounded_aux hU f g hf hb hlim

end

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Locally bounded derivatives and pointwise convergence give `C^∞_loc` convergence. Let `U ⊆ X` be open, `X` and `Y`
finite-dimensional, and let `f k : X → Y` be smooth on `U` with `f k → g` pointwise on `U`. Suppose that for every `x ∈ U` and
every `m` the derivatives `Dᵐ (f k)` are bounded near `x`, uniformly for all large `k`. Then `f k → g` in `C^∞_loc(U)`. -/
theorem tendstoCInftyLocOn_of_locally_bounded {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set X} (hU : IsOpen U) (f : ℕ → X → Y) (g : X → Y) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U)
    (hb : ∀ x ∈ U, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ m (f p.1) p.2‖ ≤ M)
    (hlim : ∀ x ∈ U, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    TendstoCInftyLocOn f g U := by
  first
  | exact _root_.solution hU f g hf hb hlim
  | (apply _root_.solution <;> assumption)

end JHolomorphic
