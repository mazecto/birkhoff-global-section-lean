import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_isOpen
import Mathlib

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞_loc` compactness on an open set `U` for pseudoholomorphic maps on domains that eventually contain
each compact subset of `U`. -/
private theorem exists_subseq_tendstoCInftyLocOn_of_eventually_subset_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (D : ℕ → Set ℂ)
    (hD : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, K ⊆ D k) (v : ℕ → ℂ → E)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (D k))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J (D k) (v k))
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w U ∧
      JHolomorphic.IsJHolomorphicOn J U w ∧ Set.MapsTo w U O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w U := by
  classical
  -- the exhausting sets
  set q : ℕ → ℝ≥0∞ := fun N => ((N : ℝ≥0∞) + 2)⁻¹ with hq
  have hqpos : ∀ N, 0 < q N := fun N => ENNReal.inv_pos.2 (by finiteness)
  have hqanti : Antitone q := fun a b hab => ENNReal.inv_le_inv.2 (by gcongr)
  set A : ℕ → Set ℂ := fun N => {z | q N < infEDist z Uᶜ ∧ ‖z‖ < (N : ℝ) + 2} with hAdef
  have hAo : ∀ N, IsOpen (A N) := fun N =>
    (isOpen_lt continuous_const continuous_infEDist).inter (isOpen_lt continuous_norm continuous_const)
  have hUmem : ∀ z, 0 < infEDist z Uᶜ → z ∈ U := fun z hz => by
    by_contra h
    exact hz.ne' (infEDist_zero_of_mem h)
  have hAU : ∀ N, A N ⊆ U := fun N z hz => hUmem z ((hqpos N).trans hz.1)
  have hAm : Monotone A := fun a b hab z hz =>
    ⟨(hqanti hab).trans_lt hz.1, hz.2.trans_le (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)⟩
  have hAu : U ⊆ ⋃ N, A N := by
    intro z hz
    have h0 : infEDist z Uᶜ ≠ 0 := fun h =>
      (hU.isClosed_compl.closure_eq ▸ mem_closure_iff_infEDist_zero.2 h : z ∈ Uᶜ) hz
    obtain ⟨n₁, hn₁⟩ := ENNReal.exists_inv_nat_lt h0
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ‖z‖
    refine Set.mem_iUnion.2 ⟨max n₁ n₂, ?_, ?_⟩
    · refine lt_of_le_of_lt (ENNReal.inv_le_inv.2 ?_) hn₁
      calc (n₁ : ℝ≥0∞) ≤ ((max n₁ n₂ : ℕ) : ℝ≥0∞) := by exact_mod_cast le_max_left _ _
        _ ≤ _ := le_self_add
    · have : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
  -- one stage: a convergent subsequence on `A N`
  have hstage : ∀ (ψ : ℕ → ℕ) (N : ℕ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto ψ atTop atTop → ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (A N) ∧
        JHolomorphic.IsJHolomorphicOn J (A N) g ∧ Set.MapsTo g (A N) O ∧
        JHolomorphic.TendstoCInftyLocOn (fun j => v (ψ (σ j))) g (A N)) := by
    intro ψ N
    by_cases hψ : Tendsto ψ atTop atTop
    swap
    · exact ⟨id, strictMono_id, fun h => absurd h hψ⟩
    set C : Set ℂ := {z | q N ≤ infEDist z Uᶜ ∧ ‖z‖ ≤ (N : ℝ) + 2} with hCdef
    have hCc : IsCompact C := by
      refine (isCompact_closedBall (0 : ℂ) ((N : ℝ) + 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_infEDist).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
      rw [mem_closedBall_zero_iff]; exact hz.2
    have hCU : C ⊆ U := fun z hz => hUmem z ((hqpos N).trans_le hz.1)
    have hAC : A N ⊆ C := fun z hz => ⟨hz.1.le, hz.2.le⟩
    obtain ⟨K', hK'c, hK'O, M, hM⟩ := hbd C hCU hCc
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
      ((hψ.eventually (hD C hCU hCc)).and (hψ.eventually hM))
    have hk : ∀ j, C ⊆ D (ψ (j + k₁)) ∧
        ∀ z ∈ C, v (ψ (j + k₁)) z ∈ K' ∧ ‖fderiv ℝ (v (ψ (j + k₁))) z‖ ≤ M :=
      fun j => hk₁ _ (Nat.le_add_left _ _)
    have hsub : ∀ j, A N ⊆ D (ψ (j + k₁)) := fun j z hz => (hk j).1 (hAC hz)
    obtain ⟨σ₀, hσ₀, g, hgs, hgh, hgO, hconv⟩ :=
      exists_subseq_tendstoCInftyLocOn_of_isOpen J O hJ (A N) (hAo N)
        (fun j => v (ψ (j + k₁))) (fun j => (hv _).mono (hsub j))
        (fun j z hz => hhol _ z (hsub j hz))
        (fun K hK _ => ⟨K', hK'c, hK'O, M, fun j z hz => (hk j).2 z (hAC (hK hz))⟩)
    refine ⟨fun j => σ₀ j + k₁, fun a b hab => by
      have := hσ₀ hab
      simp only
      omega, fun _ => ⟨g, hgs, hgh, hgO, hconv⟩⟩
  choose σf hσf hgf using hstage
  -- nested subsequences
  let Ψ : ℕ → ℕ → ℕ := fun N =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (σf id 0) (fun N ΨN => ΨN ∘ σf ΨN (N + 1)) N
  have hΨ0 : Ψ 0 = σf id 0 := rfl
  have hΨs : ∀ N, Ψ (N + 1) = Ψ N ∘ σf (Ψ N) (N + 1) := fun N => rfl
  have hΨmono : ∀ N, StrictMono (Ψ N) := by
    intro N
    induction N with
    | zero => rw [hΨ0]; exact hσf _ _
    | succ N ih => rw [hΨs]; exact ih.comp (hσf _ _)
  have hΨconv : ∀ N : ℕ, ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (A N) ∧
      JHolomorphic.IsJHolomorphicOn J (A N) g ∧ Set.MapsTo g (A N) O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (Ψ N j)) g (A N) := by
    intro N
    cases N with
    | zero => simpa [hΨ0] using hgf id 0 tendsto_id
    | succ N =>
      rw [hΨs]
      exact hgf (Ψ N) (N + 1) (hΨmono N).tendsto_atTop
  choose g hgs hgh hgO hgc using hΨconv
  have hrange : ∀ N j : ℕ, N ≤ j → Set.range (Ψ j) ⊆ Set.range (Ψ N) := by
    intro N j hNj
    induction j, hNj using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => rw [hΨs]; exact (Set.range_comp_subset_range _ _).trans ih
  -- the diagonal
  set d : ℕ → ℕ := fun j => Ψ j j with hd
  have hdmono : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    show Ψ j j < Ψ (j + 1) (j + 1)
    rw [hΨs]
    exact hΨmono j (lt_of_lt_of_le (Nat.lt_succ_self j) ((hσf _ _).id_le _))
  have hdconv : ∀ N : ℕ, JHolomorphic.TendstoCInftyLocOn (fun j => v (d j)) (g N) (A N) := by
    intro N K hK hKc m
    have hex : ∀ j : ℕ, N ≤ j → ∃ i, Ψ N i = d j := fun j hj => hrange N j hj ⟨j, rfl⟩
    set τ : ℕ → ℕ := fun j : ℕ =>
      @dite _ (∃ i : ℕ, Ψ N i = d j) (Classical.propDecidable _) (fun h => Classical.choose h)
        (fun _ => 0) with hτ
    have hτspec : ∀ j : ℕ, N ≤ j → Ψ N (τ j) = d j := by
      intro j hj
      simp only [hτ, dif_pos (hex j hj)]
      exact Classical.choose_spec (hex j hj)
    have hτt : Tendsto τ atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (Ψ N b)] with j hjN hjb
      by_contra hlt
      push_neg at hlt
      have h1 := (hΨmono N).monotone hlt.le
      rw [hτspec j hjN] at h1
      have h2 := hdmono.id_le j
      exact lt_irrefl _ (hjb.trans_le (h2.trans h1))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h := Metric.tendstoUniformlyOn_iff.1 (hgc N K hK hKc m) ε hε
    filter_upwards [hτt.eventually h, eventually_ge_atTop N] with j hj hjN x hx
    have := hj x hx
    rwa [hτspec j hjN] at this
  -- pointwise limits agree
  have hpt : ∀ (N : ℕ) (z : ℂ), z ∈ A N → Tendsto (fun j => v (d j) z) atTop (𝓝 (g N z)) := by
    intro N z hz
    have h0 := (hdconv N {z} (by simpa using hz) isCompact_singleton 0).tendsto_at rfl
    have := ((continuous_eval_const (Fin.elim0 : Fin 0 → ℂ)).tendsto _).comp h0
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hex : ∀ z : ℂ, ∃ N, z ∈ U → z ∈ A N := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hAu hz)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose Nz hfl using hex
  set w : ℂ → E := fun z => g (Nz z) z with hw
  have hwN : ∀ N : ℕ, ∀ z ∈ A N, w z = g N z := fun N z hz =>
    tendsto_nhds_unique (hpt _ z (hfl z (hAU N hz))) (hpt N z hz)
  have hwev : ∀ N : ℕ, ∀ z ∈ A N, w =ᶠ[𝓝 z] g N := fun N z hz =>
    Filter.eventually_of_mem ((hAo N).mem_nhds hz) (hwN N)
  have hwsm : ContDiffOn ℝ ∞ w U := by
    intro z hz
    have hz' := hfl z hz
    exact (((hgs _).contDiffAt ((hAo _).mem_nhds hz')).congr_of_eventuallyEq
      (hwev _ z hz')).contDiffWithinAt
  refine ⟨d, hdmono, w, hwsm, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have hz' := hfl z hz
    obtain ⟨-, hdb⟩ := hgh _ z hz'
    refine ⟨((hwsm.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)), ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [(hwev _ z hz').fderiv_eq, hwN _ z hz']
    exact hdb
  · rw [hwN _ z (hfl z hz)]
    exact hgO _ (hfl z hz)
  · intro K hK hKc m
    obtain ⟨N, hKN⟩ := hKc.elim_directed_cover A hAo (hK.trans hAu) hAm.directed_le
    refine (hdconv N K hKN hKc m).congr_right fun z hz => ?_
    exact ((hwev N z (hKN hz)).iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (D : ℕ → Set ℂ)
    (hD : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, K ⊆ D k) (v : ℕ → ℂ → E)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (D k))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J (D k) (v k))
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w U ∧
      JHolomorphic.IsJHolomorphicOn J U w ∧ Set.MapsTo w U O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w U :=
  FiniteEnergyPlane.exists_subseq_tendstoCInftyLocOn_of_eventually_subset_aux J O hJ U hU D hD v hv hhol hbd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- `C^∞_loc` compactness of pseudoholomorphic maps on varying domains. Let `J` be a smooth almost complex
structure on an open set `O` of a finite-dimensional real normed space `E`, let `U ⊆ ℂ` be open, and let `v_k` be
smooth and `J`-holomorphic on sets `D_k` such that every compact subset of `U` lies in `D_k` for all large `k`.
Assume that for every compact `K ⊆ U` there are a compact `K' ⊆ O` and a constant `M` such that `v_k(K) ⊆ K'` and
`‖Dv_k‖ ≤ M` on `K` for all large `k`. Then a subsequence converges in `C^∞_loc(U)` to a smooth `J`-holomorphic map
`w : U → O`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_eventually_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (U : Set ℂ) (hU : IsOpen U) (D : ℕ → Set ℂ)
    (hD : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, K ⊆ D k) (v : ℕ → ℂ → E)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (D k))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn J (D k) (v k))
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w U ∧
      JHolomorphic.IsJHolomorphicOn J U w ∧ Set.MapsTo w U O ∧
      JHolomorphic.TendstoCInftyLocOn (fun j => v (φ j)) w U := by
  first
  | exact _root_.solution J O hJ U hU D hD v hv hhol hbd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
