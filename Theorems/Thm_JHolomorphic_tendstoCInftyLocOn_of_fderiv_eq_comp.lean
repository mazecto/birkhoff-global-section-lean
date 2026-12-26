import Definitions.Def_JHolomorphic_Setting
import Mathlib
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_of_locally_bounded
import Theorems.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_comp

section




namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem od_all {ι : Type*} {L : Filter ι} (F : ℕ → ι → ℝ) (n : ℕ)
    (h : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, F i p ≤ M) : ∃ M : ℝ, ∀ᶠ p in L, ∀ i ≤ n, F i p ≤ M := by
  induction n with
  | zero =>
    obtain ⟨M, hM⟩ := h 0 le_rfl
    exact ⟨M, hM.mono fun p hp i hi => by rw [Nat.le_zero.1 hi]; exact hp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih fun i hi => h i (hi.trans (Nat.le_succ n))
    obtain ⟨M', hM'⟩ := h (n + 1) le_rfl
    refine ⟨max M M', ?_⟩
    filter_upwards [hM, hM'] with p h1 h2 i hi
    rcases Nat.le_succ_iff.1 hi with hi | hi
    · exact (h1 i hi).trans (le_max_left _ _)
    · rw [hi]; exact h2.trans (le_max_right _ _)

private theorem od_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} (hU : IsOpen U) {W : Set Y} (hW : IsOpen W) (f : ℕ → X → Y) (g : ℕ → Y → Z)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) W) (hfW : ∀ k, MapsTo (f k) U W)
    (L : Filter (ℕ × X)) (hL : ∀ᶠ p in L, p.2 ∈ U) (n : ℕ)
    (h1 : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (f p.1) p.2‖ ≤ M)
    (h2 : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (g p.1) (f p.1 p.2)‖ ≤ M) :
    ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ n (fun x => g p.1 (f p.1 x)) p.2‖ ≤ M := by
  obtain ⟨M₂, hM₂⟩ := od_all (fun i (p : ℕ × X) => ‖iteratedFDeriv ℝ i (f p.1) p.2‖) n h1
  obtain ⟨M₁, hM₁⟩ := od_all (fun i (p : ℕ × X) => ‖iteratedFDeriv ℝ i (g p.1) (f p.1 p.2)‖) n h2
  obtain ⟨M, hM⟩ := FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_comp (X := X) (Y := Y) (Z := Z) n M₁ M₂
  refine ⟨M, ?_⟩
  filter_upwards [hL, hM₁, hM₂] with p hp h1 h2
  have := hM (g p.1) (f p.1) U W hU.uniqueDiffOn hW.uniqueDiffOn ((hg p.1).of_le (by exact_mod_cast le_top))
    ((hf p.1).of_le (by exact_mod_cast le_top)) (hfW p.1) p.2 hp
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hW (hfW p.1 hp)]; exact h1 i hi)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hU hp]; exact h2 i hi)
  rwa [iteratedFDerivWithin_of_isOpen n hU hp] at this

private theorem od_bdd {ι E : Type*} [NormedAddCommGroup E] {L : Filter ι} {F : ι → E} {a : E} (h : Tendsto F L (𝓝 a)) :
    ∃ M : ℝ, ∀ᶠ p in L, ‖F p‖ ≤ M :=
  ⟨‖a‖ + 1, (h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hp => hp.le⟩

private theorem od_cont {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ ∞ f U)
    (i : ℕ) {x : X} (hx : x ∈ U) : ContinuousAt (iteratedFDeriv ℝ i f) x := by
  have h0 := hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hU.uniqueDiffOn
  exact (h0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen i hU hx).symm)).continuousAt (hU.mem_nhds hx)

private theorem od_prod {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set X} (hU : IsOpen U) {L : Filter (ℕ × X)} (hLU : ∀ᶠ p in L, p.2 ∈ U)
    (a : ℕ → X → E) (b : ℕ → X → F) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) U) (hb : ∀ k, ContDiffOn ℝ ∞ (b k) U) (i : ℕ)
    (h1 : ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (a p.1) p.2‖ ≤ M)
    (h2 : ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (b p.1) p.2‖ ≤ M) :
    ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (fun x => (a p.1 x, b p.1 x)) p.2‖ ≤ M := by
  obtain ⟨M, hM⟩ := h1
  obtain ⟨M', hM'⟩ := h2
  refine ⟨max M M', ?_⟩
  filter_upwards [hLU, hM, hM'] with p hp h1 h2
  rw [iteratedFDeriv_prodMk ((ha p.1).contDiffAt (hU.mem_nhds hp)) ((hb p.1).contDiffAt (hU.mem_nhds hp))
    (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max h1 h2

private theorem tendstoCInftyLocOn_of_fderiv_eq_comp_aux {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set X} (hU : IsOpen U) {W : Set (X × Y × Z)} (hW : IsOpen W)
    (Θ : X × Y × Z → X →L[ℝ] Y) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (ℓ : ℕ → X × Y → Z) (ℓ₀ : X × Y → Z) (hℓ : ∀ k, ContDiff ℝ ∞ (ℓ k)) (hℓ₀ : ContDiff ℝ ∞ ℓ₀)
    (hℓℓ : TendstoCInftyLocOn ℓ ℓ₀ univ)
    (s : ℕ → X → Y) (s₀ : X → Y) (hs : ∀ k, ContDiffOn ℝ ∞ (s k) U)
    (hmem : ∀ k, ∀ x ∈ U, (x, s k x, ℓ k (x, s k x)) ∈ W) (hmem₀ : ∀ x ∈ U, (x, s₀ x, ℓ₀ (x, s₀ x)) ∈ W)
    (hD : ∀ k, ∀ x ∈ U, fderiv ℝ (s k) x = Θ (x, s k x, ℓ k (x, s k x)))
    (hlim : ∀ x ∈ U, Tendsto (fun p : ℕ × X => s p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (s₀ x))) :
    TendstoCInftyLocOn s s₀ U := by
  haveI : ProperSpace (X × Y) := FiniteDimensional.proper_real _
  refine tendstoCInftyLocOn_of_locally_bounded hU s s₀ hs (fun x₀ hx₀ m => ?_) fun x hx =>
    (hlim x hx).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  set L : Filter (ℕ × X) := atTop ×ˢ 𝓝 x₀ with hLdef
  have hsnd : Tendsto (Prod.snd : ℕ × X → X) L (𝓝 x₀) := tendsto_snd
  have hfst : Tendsto (Prod.fst : ℕ × X → ℕ) L atTop := tendsto_fst
  have hLU : ∀ᶠ p in L, p.2 ∈ U := hsnd.eventually (hU.mem_nhds hx₀)
  have hz : Tendsto (fun p : ℕ × X => (p.2, s p.1 p.2)) L (𝓝 (x₀, s₀ x₀)) := hsnd.prodMk_nhds (hlim x₀ hx₀)
  have hℓj : ∀ i, Tendsto (fun p : ℕ × X => iteratedFDeriv ℝ i (ℓ p.1) (p.2, s p.1 p.2)) L
      (𝓝 (iteratedFDeriv ℝ i ℓ₀ (x₀, s₀ x₀))) := fun i => by
    refine tendsto_comp_of_locally_uniform_limit
      (F := fun p : ℕ × X => iteratedFDeriv ℝ i (ℓ p.1)) (f := iteratedFDeriv ℝ i ℓ₀)
      (hℓ₀.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousAt hz ?_
    intro u hu
    exact ⟨Metric.closedBall _ 1, Metric.closedBall_mem_nhds _ one_pos,
      hfst.eventually (hℓℓ _ (subset_univ _) (isCompact_closedBall _ 1) i u hu)⟩
  have hℓ0 : Tendsto (fun p : ℕ × X => ℓ p.1 (p.2, s p.1 p.2)) L (𝓝 (ℓ₀ (x₀, s₀ x₀))) := by
    have h2 := ((continuousMultilinearCurryFin0 ℝ (X × Y) Z).continuous.tendsto _).comp (hℓj 0)
    simpa [Function.comp_def] using h2
  have hj : Tendsto (fun p : ℕ × X => (p.2, s p.1 p.2, ℓ p.1 (p.2, s p.1 p.2))) L
      (𝓝 (x₀, s₀ x₀, ℓ₀ (x₀, s₀ x₀))) := hsnd.prodMk_nhds ((hlim x₀ hx₀).prodMk_nhds hℓ0)
  have hzs : ∀ k, ContDiffOn ℝ ∞ (fun x => (x, s k x)) U := fun k => contDiffOn_id.prodMk (hs k)
  have hcs : ∀ k, ContDiffOn ℝ ∞ (fun x => ℓ k (x, s k x)) U := fun k => (hℓ k).comp_contDiffOn (hzs k)
  have hid : ∀ i, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (fun x : X => x) p.2‖ ≤ M := fun i =>
    od_bdd (((contDiff_id (𝕜 := ℝ) (E := X) (n := ∞)).continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).continuousAt.tendsto.comp hsnd)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · obtain ⟨M, hM⟩ := od_bdd (hlim x₀ hx₀)
      exact ⟨M, hM.mono fun p hp => by rwa [norm_iteratedFDeriv_zero]⟩
    · have ih' : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (s p.1) p.2‖ ≤ M := fun i hi =>
        ih i (Nat.lt_succ_of_le hi)
      have h1 : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (fun x => (x, s p.1 x)) p.2‖ ≤ M := fun i hi =>
        od_prod hU hLU (fun _ x => x) s (fun _ => contDiffOn_id) hs i (hid i) (ih' i hi)
      have h2 : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L, ‖iteratedFDeriv ℝ i (fun x => ℓ p.1 (x, s p.1 x)) p.2‖ ≤ M := fun i hi =>
        od_comp hU isOpen_univ (fun k x => (x, s k x)) ℓ hzs (fun k => (hℓ k).contDiffOn) (fun _ _ _ => trivial) L hLU i
          (fun i' hi' => h1 i' (hi'.trans hi)) (fun i' _ => od_bdd (hℓj i'))
      have h3 : ∀ i ≤ n, ∃ M : ℝ, ∀ᶠ p in L,
          ‖iteratedFDeriv ℝ i (fun x => (x, s p.1 x, ℓ p.1 (x, s p.1 x))) p.2‖ ≤ M := fun i hi =>
        od_prod hU hLU (fun _ x => x) (fun k x => (s k x, ℓ k (x, s k x))) (fun _ => contDiffOn_id)
          (fun k => (hs k).prodMk (hcs k)) i (hid i) (od_prod hU hLU s (fun k x => ℓ k (x, s k x)) hs hcs i (ih' i hi) (h2 i hi))
      obtain ⟨M, hM⟩ := od_comp hU hW (fun k x => (x, s k x, ℓ k (x, s k x))) (fun _ => Θ)
        (fun k => contDiffOn_id.prodMk ((hs k).prodMk (hcs k))) (fun _ => hΘ) (fun k x hx => hmem k x hx) L hLU n h3
        (fun i _ => od_bdd ((od_cont hW hΘ i (hmem₀ x₀ hx₀)).tendsto.comp hj))
      refine ⟨M, ?_⟩
      filter_upwards [hLU, hM] with p hp h4
      rw [← norm_iteratedFDeriv_fderiv]
      have e : fderiv ℝ (s p.1) =ᶠ[𝓝 p.2] fun x => Θ (x, s p.1 x, ℓ p.1 (x, s p.1 x)) := by
        filter_upwards [hU.mem_nhds hp] with x hx using hD p.1 x hx
      rw [(e.iteratedFDeriv ℝ n).eq_of_nhds]
      exact h4

end JHolomorphic

open JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem solution {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set X} (hU : IsOpen U) {W : Set (X × Y × Z)} (hW : IsOpen W)
    (Θ : X × Y × Z → X →L[ℝ] Y) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (ℓ : ℕ → X × Y → Z) (ℓ₀ : X × Y → Z) (hℓ : ∀ k, ContDiff ℝ ∞ (ℓ k)) (hℓ₀ : ContDiff ℝ ∞ ℓ₀)
    (hℓℓ : TendstoCInftyLocOn ℓ ℓ₀ univ)
    (s : ℕ → X → Y) (s₀ : X → Y) (hs : ∀ k, ContDiffOn ℝ ∞ (s k) U)
    (hmem : ∀ k, ∀ x ∈ U, (x, s k x, ℓ k (x, s k x)) ∈ W) (hmem₀ : ∀ x ∈ U, (x, s₀ x, ℓ₀ (x, s₀ x)) ∈ W)
    (hD : ∀ k, ∀ x ∈ U, fderiv ℝ (s k) x = Θ (x, s k x, ℓ k (x, s k x)))
    (hlim : ∀ x ∈ U, Tendsto (fun p : ℕ × X => s p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (s₀ x))) :
    TendstoCInftyLocOn s s₀ U :=
  tendstoCInftyLocOn_of_fderiv_eq_comp_aux hU hW Θ hΘ ℓ ℓ₀ hℓ hℓ₀ hℓℓ s s₀ hs hmem hmem₀ hD hlim

end

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Convergence of solutions of total differential equations. Let `X`, `Y`, `Z` be finite-dimensional, `U ⊆ X` open, `Θ` smooth on
an open set `W ⊆ X × Y × Z`, and `ℓ k → ℓ₀` in `C^∞_loc(X × Y, Z)`. Let `s k` be smooth on `U` with
`D(s k)(x) = Θ(x, s k x, ℓ k (x, s k x))`, where the argument of `Θ` lies in `W`, also for the limits. If `s k → s₀` locally
uniformly on `U`, in the form `s k y → s₀ x` as `k → ∞` and `y → x`, then `s k → s₀` in `C^∞_loc(U)`. -/
theorem tendstoCInftyLocOn_of_fderiv_eq_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {U : Set X} (hU : IsOpen U) {W : Set (X × Y × Z)} (hW : IsOpen W)
    (Θ : X × Y × Z → X →L[ℝ] Y) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (ℓ : ℕ → X × Y → Z) (ℓ₀ : X × Y → Z) (hℓ : ∀ k, ContDiff ℝ ∞ (ℓ k)) (hℓ₀ : ContDiff ℝ ∞ ℓ₀)
    (hℓℓ : TendstoCInftyLocOn ℓ ℓ₀ univ)
    (s : ℕ → X → Y) (s₀ : X → Y) (hs : ∀ k, ContDiffOn ℝ ∞ (s k) U)
    (hmem : ∀ k, ∀ x ∈ U, (x, s k x, ℓ k (x, s k x)) ∈ W) (hmem₀ : ∀ x ∈ U, (x, s₀ x, ℓ₀ (x, s₀ x)) ∈ W)
    (hD : ∀ k, ∀ x ∈ U, fderiv ℝ (s k) x = Θ (x, s k x, ℓ k (x, s k x)))
    (hlim : ∀ x ∈ U, Tendsto (fun p : ℕ × X => s p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (s₀ x))) :
    TendstoCInftyLocOn s s₀ U := by
  first
  | exact _root_.solution hU hW Θ hΘ ℓ ℓ₀ hℓ hℓ₀ hℓℓ s s₀ hs hmem hmem₀ hD hlim
  | (apply _root_.solution <;> assumption)

end JHolomorphic
