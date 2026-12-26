import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded

section




namespace FiniteEnergyPlane

section TNBA

open Set Filter Topology
open scoped ContDiff NNReal Real

private theorem tnba_bdd {F : Type*} [NormedAddCommGroup F] (h : ℝ × ℝ → F) (hc : Continuous h)
    (h1 : ∀ s a, h (s + 1, a) = h (s, a)) (h2 : ∀ s a, h (s, a + 2 * π) = h (s, a)) :
    ∃ B, ∀ p, ‖h p‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, fun p => ?_⟩
  obtain ⟨s, hs, hs'⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => h (s, p.2)) (c := 1)
    (fun s => h1 s p.2) one_pos p.1
  obtain ⟨a, ha, ha'⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun a => h (s, a)) (c := 2 * π)
    (fun a => h2 s a) Real.two_pi_pos p.2
  have e : h p = h (s, a) := hs'.trans ha'
  rw [e]
  exact hB _ ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ha⟩

private theorem tnba_smooth (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (b : ℝ) (α : ℝ → ℝ)
    (hα : ∀ s, HasDerivAt α (g (s, α s) - b) s) : ContDiff ℝ ∞ α := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hα s).continuousAt)
  | succ n ih =>
    have : deriv α = fun s => g (s, α s) - b := funext fun s => (hα s).deriv
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hα s).differentiableAt, by simp, ?_⟩
    rw [this]
    exact ((hg.of_le (by exact_mod_cast le_top)).comp (contDiff_id.prodMk ih)).sub contDiff_const

/-- If one solution of `α' = g(s, α)` gains more than `2π` over a period, there is a smooth solution of
`α' = g(s, α) - b`, for some `b > 0`, that gains exactly `2π`. -/
private theorem tnba_main (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ s a, g (s + 1, a) = g (s, a)) (h2 : ∀ s a, g (s, a + 2 * π) = g (s, a))
    (α₀ : ℝ → ℝ) (hα₀ : ∀ s, HasDerivAt α₀ (g (s, α₀ s)) s) (hgain : 2 * π < α₀ 1 - α₀ 0) :
    ∃ (b : ℝ) (α : ℝ → ℝ), 0 < b ∧ ContDiff ℝ ∞ α ∧ (∀ s, HasDerivAt α (g (s, α s) - b) s) ∧
      ∀ s, α (s + 1) = α s + 2 * π := by
  obtain ⟨B, hB⟩ := tnba_bdd g hg.continuous h1 h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzWith K g := by
    obtain ⟨K, hK⟩ := tnba_bdd (fderiv ℝ g) (hg.continuous_fderiv (by simp))
      (fun s a => by
        have := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (s, a)) ((1 : ℝ), (0 : ℝ))
        have e : (fun x : ℝ × ℝ => g (x + (1, 0))) = g := funext fun x => by
          have := h1 x.1 x.2
          simpa [Prod.add_def] using this
        rw [e] at this
        simpa using this.symm)
      (fun s a => by
        have := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (s, a)) ((0 : ℝ), 2 * π)
        have e : (fun x : ℝ × ℝ => g (x + (0, 2 * π))) = g := funext fun x => by
          have := h2 x.1 x.2
          simpa [Prod.add_def] using this
        rw [e] at this
        simpa using this.symm)
    refine ⟨⟨K, (norm_nonneg _).trans (hK 0)⟩, lipschitzWith_of_nnnorm_fderiv_le
      (hg.differentiable (by simp)) fun p => ?_⟩
    exact_mod_cast hK p
  have hex : ∀ b x : ℝ, ∃! γ : ℝ → ℝ × ℝ, γ 0 = (0, x) ∧
      ∀ t, HasDerivAt γ ((fun p : ℝ × ℝ => ((1 : ℝ), g p - b)) (γ t)) t := by
    intro b x
    have hL : LipschitzWith (max 0 (K + 0)) (fun p : ℝ × ℝ => ((1 : ℝ), g p - b)) :=
      (LipschitzWith.const (1 : ℝ)).prodMk (hK.sub (LipschitzWith.const b))
    refine existsUnique_integralCurve_of_lipschitzWith_of_bounded hL (B := 1 + (B + |b|)) ?_ (0, x)
    intro p
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp; positivity
    · have := norm_sub_le (g p) b
      have := hB p
      simp only [Real.norm_eq_abs] at *
      linarith
  have hlift : ∀ b (α : ℝ → ℝ), (∀ s, HasDerivAt α (g (s, α s) - b) s) →
      ∀ t, HasDerivAt (fun s => (s, α s)) ((fun p : ℝ × ℝ => ((1 : ℝ), g p - b)) (t, α t)) t :=
    fun b α h t => (hasDerivAt_id t).prodMk (h t)
  have huniq : ∀ b (α β : ℝ → ℝ), (∀ s, HasDerivAt α (g (s, α s) - b) s) →
      (∀ s, HasDerivAt β (g (s, β s) - b) s) → α 0 = β 0 → α = β := by
    intro b α β ha hb h0
    have := (hex b (α 0)).unique ⟨rfl, hlift b α ha⟩ ⟨by simp [h0], hlift b β hb⟩
    exact funext fun s => congrArg Prod.snd (congrFun this s)
  have hsol : ∀ b : ℝ, ∃ α : ℝ → ℝ, α 0 = α₀ 0 ∧ ∀ s, HasDerivAt α (g (s, α s) - b) s := by
    intro b
    obtain ⟨γ, ⟨h0, hγ⟩, -⟩ := hex b (α₀ 0)
    have hfst : ∀ s, (γ s).1 = s := by
      have hd : ∀ s, HasDerivAt (fun s => (γ s).1 - s) 0 s := fun s =>
        ((hasFDerivAt_fst.comp_hasDerivAt s (hγ s)).sub (hasDerivAt_id s)).congr_deriv (by simp)
      intro s
      have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) s 0
      simp [h0] at this
      linarith
    refine ⟨fun s => (γ s).2, by simp [h0], fun s => ?_⟩
    have := hasFDerivAt_snd.comp_hasDerivAt s (hγ s)
    have e : γ s = (s, (γ s).2) := Prod.ext (hfst s) rfl
    rw [← e]
    exact this.congr_deriv (by simp)
  choose A hA0 hA using hsol
  have hA00 : A 0 = α₀ := huniq 0 _ _ (hA 0) (by simpa using hα₀) (hA0 0)
  have hcont : Continuous fun b => A b 1 := by
    rw [continuous_iff_continuousAt]
    intro b₀
    have hbd : ∀ b, dist (A b 1) (A b₀ 1) ≤ gronwallBound 0 K (|b - b₀| + 0) (1 - 0) := by
      intro b
      refine dist_le_of_approx_trajectories_ODE (v := fun t x => g (t, x) - b₀) (K := K)
        (f' := fun t => g (t, A b t) - b) (g' := fun t => g (t, A b₀ t) - b₀) ?_
        (fun s _ => (hA b s).continuousAt.continuousWithinAt) (fun s _ => (hA b s).hasDerivWithinAt)
        ?_ (fun s _ => (hA b₀ s).continuousAt.continuousWithinAt)
        (fun s _ => (hA b₀ s).hasDerivWithinAt) ?_ ?_ 1 ⟨zero_le_one, le_rfl⟩
      · intro t
        have h : LipschitzWith K fun x : ℝ => g (t, x) := by
          exact (hK.comp (LipschitzWith.prodMk_left t)).weaken (by simp)
        simpa using h.sub (LipschitzWith.const b₀)
      · intro t _
        rw [Real.dist_eq]
        have : g (t, A b t) - b - (g (t, A b t) - b₀) = -(b - b₀) := by ring
        rw [this, abs_neg]
      · intro t _; simp
      · simp [hA0]
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hbd ?_
    have hc : Continuous fun b => gronwallBound 0 K (|b - b₀| + 0) (1 - 0) :=
      (gronwallBound_continuous_ε 0 K (1 - 0)).comp (by fun_prop)
    have := hc.tendsto b₀
    simpa [gronwallBound_ε0] using this
  have hend : A B 1 ≤ A B 0 := by
    refine antitone_of_deriv_nonpos (fun s => (hA B s).differentiableAt) (fun s => ?_) zero_le_one
    rw [(hA B s).deriv]
    have := (le_abs_self _).trans (hB (s, A B s))
    linarith
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ Icc 0 B, A b 1 = α₀ 0 + 2 * π := by
    refine intermediate_value_Icc' hB0 hcont.continuousOn ⟨?_, ?_⟩
    · rw [hA0] at hend; linarith [Real.pi_pos]
    · show _ ≤ A 0 1
      rw [hA00]; linarith
  refine ⟨b, A b, lt_of_le_of_ne hb.1 ?_, tnba_smooth g hg b _ (hA b), hA b, ?_⟩
  · rintro rfl
    rw [hA00] at hb1; linarith
  · have h : (fun s => A b (s + 1) - 2 * π) = A b := by
      refine huniq b _ _ (fun s => ?_) (hA b) (by simp [hb1, hA0])
      have := ((hA b (s + 1)).comp_add_const s 1).sub_const (2 * π)
      have e : g (s, A b (s + 1) - 2 * π) = g (s + 1, A b (s + 1)) := by
        rw [h1, ← h2 s (A b (s + 1) - 2 * π)]; ring_nf
      rw [e]; exact this
    intro s
    have := congrFun h s
    change A b (s + 1) - 2 * π = A b s at this
    linarith


end TNBA

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ s a, g (s + 1, a) = g (s, a)) (h2 : ∀ s a, g (s, a + 2 * π) = g (s, a))
    (α₀ : ℝ → ℝ) (hα₀ : ∀ s, HasDerivAt α₀ (g (s, α₀ s)) s) (hgain : 2 * π < α₀ 1 - α₀ 0) :
    ∃ (b : ℝ) (α : ℝ → ℝ), 0 < b ∧ ContDiff ℝ ∞ α ∧ (∀ s, HasDerivAt α (g (s, α s) - b) s) ∧
      ∀ s, α (s + 1) = α s + 2 * π :=
  tnba_main g hg h1 h2 α₀ hα₀ hgain

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `g(s, a)` be smooth, `1`-periodic in `s` and `2π`-periodic in `a`. If some solution of
`α' = g(s, α)` gains more than `2π` over `[0, 1]`, then for some `b > 0` the equation `α' = g(s, α) - b`
has a smooth solution with `α(s + 1) = α(s) + 2π`. -/
theorem exists_ode_sub_const_add_two_pi (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (h1 : ∀ s a, g (s + 1, a) = g (s, a)) (h2 : ∀ s a, g (s, a + 2 * π) = g (s, a))
    (α₀ : ℝ → ℝ) (hα₀ : ∀ s, HasDerivAt α₀ (g (s, α₀ s)) s) (hgain : 2 * π < α₀ 1 - α₀ 0) :
    ∃ (b : ℝ) (α : ℝ → ℝ), 0 < b ∧ ContDiff ℝ ∞ α ∧ (∀ s, HasDerivAt α (g (s, α s) - b) s) ∧
      ∀ s, α (s + 1) = α s + 2 * π := by
  first
  | exact _root_.solution g hg h1 h2 α₀ hα₀ hgain
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
