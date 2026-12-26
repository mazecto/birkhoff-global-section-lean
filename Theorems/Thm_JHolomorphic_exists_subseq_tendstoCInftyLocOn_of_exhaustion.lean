import Definitions.Def_JHolomorphic_Setting
import Mathlib
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp

section




namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

private theorem jc_diag (P : ℕ → (ℕ → ℕ) → Prop) (h1 : ∀ N ψ, StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P N (ψ ∘ σ))
    (h2 : ∀ N ψ ψ', P N ψ → (∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∀ᶠ j in atTop, ψ (τ j) = ψ' j) → P N ψ') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ N, P N φ := by
  choose! σf hσf hP using h1
  let Ψ : ℕ → ℕ → ℕ := fun N =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (id ∘ σf 0 id) (fun N ΨN => ΨN ∘ σf (N + 1) ΨN) N
  have hΨ0 : Ψ 0 = id ∘ σf 0 id := rfl
  have hΨs : ∀ N, Ψ (N + 1) = Ψ N ∘ σf (N + 1) (Ψ N) := fun N => rfl
  have hΨmono : ∀ N, StrictMono (Ψ N) := by
    intro N
    induction N with
    | zero => rw [hΨ0]; exact strictMono_id.comp (hσf _ _ strictMono_id)
    | succ N ih => rw [hΨs]; exact ih.comp (hσf _ _ ih)
  have hΨP : ∀ N, P N (Ψ N) := by
    intro N
    cases N with
    | zero => rw [hΨ0]; exact hP _ _ strictMono_id
    | succ N => rw [hΨs]; exact hP _ _ (hΨmono N)
  have hrange : ∀ N j : ℕ, N ≤ j → Set.range (Ψ j) ⊆ Set.range (Ψ N) := by
    intro N j hNj
    induction j, hNj using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => rw [hΨs]; exact (Set.range_comp_subset_range _ _).trans ih
  have hdmono : StrictMono fun j => Ψ j j := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    show Ψ j j < Ψ (j + 1) (j + 1)
    rw [hΨs]
    exact hΨmono j (lt_of_lt_of_le (Nat.lt_succ_self j) ((hσf _ _ (hΨmono j)).id_le _))
  refine ⟨fun j => Ψ j j, hdmono, fun N => h2 N _ _ (hΨP N) ?_⟩
  have hex : ∀ j : ℕ, ∃ i, N ≤ j → Ψ N i = Ψ j j := fun j => by
    by_cases hj : N ≤ j
    · obtain ⟨i, hi⟩ := hrange N j hj ⟨j, rfl⟩
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose τ hτ using hex
  refine ⟨τ, ?_, (eventually_ge_atTop N).mono hτ⟩
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (Ψ N b)] with j hjN hjb
  by_contra hlt
  push_neg at hlt
  have h1 := (hΨmono N).monotone hlt.le
  rw [hτ j hjN] at h1
  have h2 := hdmono.id_le j
  exact lt_irrefl _ (hjb.trans_le (h2.trans h1))

private theorem jc_pt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℕ → X → Y} {g : X → Y} {O : Set X} (h : TendstoCInftyLocOn f g O) {x : X} (hx : x ∈ O) :
    Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
  have h0 := (h {x} (by simpa using hx) isCompact_singleton 0).tendsto_at rfl
  have := ((continuous_eval_const (Fin.elim0 : Fin 0 → X)).tendsto _).comp h0
  simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this

private theorem jc_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem jc_holo_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (u : ℂ → E) (c : ℂ) (s : ℝ)
    (z : ℂ) (hd : DifferentiableAt ℝ u (c + s • z)) :
    HasFDerivAt (fun z => u (c + s • z)) (s • fderiv ℝ u (c + s • z)) z ∧
      dbarJ J (fun z => u (c + s • z)) z = s • dbarJ J u (c + s • z) := by
  have h1 : HasFDerivAt (fun z : ℂ => c + s • z) (s • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul s).const_add c
  have h2 := hd.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun z => u (c + s • z)) (s • fderiv ℝ u (c + s • z)) z := by
    refine h2.congr_fderiv ?_
    ext v; simp
  refine ⟨h3, ?_⟩
  unfold dbarJ
  rw [h3.fderiv]
  simp [smul_add]

private theorem jc_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O)
    (v : ℕ → ℂ → E) (c : ℂ) (r : ℝ) (hr : 0 < r) (K' : Set E) (hK' : IsCompact K') (hK'O : K' ⊆ O) (M : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) (ball c r) ∧ IsJHolomorphicOn (Jν k) (ball c r) (v k) ∧
      ∀ z ∈ ball c r, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℂ → E, ContDiffOn ℝ ∞ g (ball c r) ∧ IsJHolomorphicOn J (ball c r) g ∧
      MapsTo g (ball c r) O ∧ TendstoCInftyLocOn (fun j => v (σ j)) g (ball c r) := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hv
  have hk := fun j => hk₁ (j + k₁) (Nat.le_add_left _ _)
  have hm : MapsTo (fun z : ℂ => c + r • z) (ball 0 1) (ball c r) := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have ha : ContDiff ℝ ∞ (fun z : ℂ => c + r • z) := contDiff_const.add (contDiff_id.const_smul r)
  have hm' : MapsTo (fun z : ℂ => (-(r⁻¹ • c)) + r⁻¹ • z) (ball c r) (ball 0 1) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    show -(r⁻¹ • c) + r⁻¹ • z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, show -(r⁻¹ • c) + r⁻¹ • z = r⁻¹ • (z - c) by rw [smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 hr).le, inv_mul_lt_iff₀ hr]
    linarith
  have ha' : ContDiff ℝ ∞ (fun z : ℂ => (-(r⁻¹ • c)) + r⁻¹ • z) := contDiff_const.add (contDiff_id.const_smul r⁻¹)
  have hinv : ∀ z : ℂ, c + r • ((-(r⁻¹ • c)) + r⁻¹ • z) = z := fun z => by
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul]; abel
  have hdiff : ∀ j, ∀ z ∈ ball c r, DifferentiableAt ℝ (v (j + k₁)) z := fun j z hz => ((hk j).2.1 z hz).1
  have hsm : ∀ j, ContDiffOn ℝ ∞ (fun z => v (j + k₁) (c + r • z)) (ball 0 1) := fun j =>
    (hk j).1.comp ha.contDiffOn hm
  obtain ⟨σ, hσ, g, hg1, hg2, hg3, hg4⟩ := exists_subseq_tendstoCInftyLocOn J (fun j => Jν (j + k₁)) O K' hJ
    (fun _ => hJν _) (fun K hK hKc m => fun u hu => (tendsto_add_atTop_nat k₁).eventually (hconv K hK hKc m u hu))
    hK' hK'O (fun j z => v (j + k₁) (c + r • z)) (fun j => (hsm j).of_le (by simp))
    (fun j z hz => ⟨(jc_holo_comp (Jν (j + k₁)) _ c r z (hdiff j _ (hm hz))).1.differentiableAt, by
      rw [(jc_holo_comp (Jν (j + k₁)) _ c r z (hdiff j _ (hm hz))).2, ((hk j).2.1 _ (hm hz)).2, smul_zero]⟩)
    (fun j z hz => ((hk j).2.2 _ (hm hz)).1) (r * M)
    (fun j z hz => by
      rw [(jc_holo_comp J _ c r z (hdiff j _ (hm hz))).1.fderiv, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left ((hk j).2.2 _ (hm hz)).2 hr.le)
  refine ⟨fun j => σ j + k₁, fun a b hab => Nat.add_lt_add_right (hσ hab) k₁,
    fun z => g ((-(r⁻¹ • c)) + r⁻¹ • z), hg1.comp ha'.contDiffOn hm', fun z hz => ?_, fun z hz => hK'O (hg3 (hm' hz)), ?_⟩
  · have h := jc_holo_comp J g (-(r⁻¹ • c)) r⁻¹ z (hg2 _ (hm' hz)).1
    exact ⟨h.1.differentiableAt, by rw [h.2, (hg2 _ (hm' hz)).2, smul_zero]⟩
  · have h := FiniteEnergyPlane.tendstoCInftyLocOn_comp isOpen_ball isOpen_ball (fun _ => fun z : ℂ => (-(r⁻¹ • c)) + r⁻¹ • z)
      (fun z : ℂ => (-(r⁻¹ • c)) + r⁻¹ • z) (fun j z => v (σ j + k₁) (c + r • z)) g (fun _ => ha'.contDiffOn) ha'.contDiffOn
      (fun j => hsm (σ j)) hg1 (fun _ => hm') hm' (jc_const _ _) hg4
    simpa only [Function.comp_def, hinv] using h

private theorem exists_subseq_tendstoCInftyLocOn_of_exhaustion_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → E) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (U k)) (hhol : ∀ k, IsJHolomorphicOn (Jν k) (U k) (v k))
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w W ∧ IsJHolomorphicOn J W w ∧ MapsTo w W O ∧
      TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  -- a countable family of balls
  set c : ℕ → ℂ := fun N => TopologicalSpace.denseSeq ℂ N.unpair.1 with hc
  set r : ℕ → ℝ := fun N => 1 / ((N.unpair.2 : ℝ) + 1) with hrdef
  have hr : ∀ N, 0 < r N := fun N => by simp only [hrdef]; positivity
  have hcov : ∀ z ∈ W, ∃ N, z ∈ ball (c N) (r N) ∧ closedBall (c N) (r N) ⊆ W := by
    intro z hz
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine ⟨Nat.pair i n, ?_, fun y hy => hεW ?_⟩
    · simpa [hc, hrdef, mem_ball] using hi
    · simp only [hc, hrdef, Nat.unpair_pair, mem_closedBall] at hy
      rw [mem_ball]
      calc dist y z ≤ dist y (TopologicalSpace.denseSeq ℂ i) + dist z (TopologicalSpace.denseSeq ℂ i) :=
            dist_triangle_right _ _ _
        _ < ε := by linarith
  obtain ⟨φ, hφ, hP⟩ := jc_diag (fun N ψ => closedBall (c N) (r N) ⊆ W → ∃ g : ℂ → E,
      ContDiffOn ℝ ∞ g (ball (c N) (r N)) ∧ IsJHolomorphicOn J (ball (c N) (r N)) g ∧
      MapsTo g (ball (c N) (r N)) O ∧ TendstoCInftyLocOn (fun j => v (ψ j)) g (ball (c N) (r N))) (by
    intro N ψ hψ
    by_cases hN : closedBall (c N) (r N) ⊆ W
    swap
    · exact ⟨id, strictMono_id, fun h => absurd h hN⟩
    obtain ⟨K', hK', hK'O, M, hM⟩ := hbd _ hN (isCompact_closedBall _ _)
    have hψt := hψ.tendsto_atTop
    obtain ⟨σ, hσ, h⟩ := jc_ball J (fun k => Jν (ψ k)) O hJ (fun _ => hJν _)
      (fun K hK hKc m => fun u hu => hψt.eventually (hconv K hK hKc m u hu)) (fun k => v (ψ k)) (c N) (r N) (hr N) K' hK' hK'O M (by
        filter_upwards [hψt.eventually hM, hψt.eventually (hUW _ hN (isCompact_closedBall _ _))] with k h1 h2
        have h3 := ball_subset_closedBall.trans h2
        exact ⟨(hv _).mono h3, fun z hz => hhol _ z (h3 hz), fun z hz => h1 z (ball_subset_closedBall hz)⟩)
    exact ⟨σ, hσ, fun _ => h⟩) (by
    rintro N ψ ψ' h ⟨τ, hτ, hτe⟩ hN
    obtain ⟨g, h1, h2, h3, h4⟩ := h hN
    refine ⟨g, h1, h2, h3, fun K hK hKc m u hu => ?_⟩
    filter_upwards [hτ.eventually (h4 K hK hKc m u hu), hτe] with j hj he
    rwa [he] at hj)
  choose! g hg1 hg2 hg3 hg4 using hP
  choose! i hi1 hi2 using hcov
  set w : ℂ → E := fun z => g (i z) z with hw
  have hwN : ∀ N, closedBall (c N) (r N) ⊆ W → ∀ z ∈ ball (c N) (r N), w z = g N z := fun N hN z hz => by
    have hzW := hN (ball_subset_closedBall hz)
    exact tendsto_nhds_unique (jc_pt (hg4 _ (hi2 z hzW)) (hi1 z hzW)) (jc_pt (hg4 N hN) hz)
  have hwev : ∀ z ∈ W, w =ᶠ[𝓝 z] g (i z) := fun z hz =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (hi1 z hz)) (hwN _ (hi2 z hz))
  refine ⟨φ, hφ, w, fun z hz => ?_, fun z hz => ?_, fun z hz => hg3 _ (hi2 z hz) (hi1 z hz), fun K hK hKc m => ?_⟩
  · exact (((hg1 _ (hi2 z hz)).contDiffAt (isOpen_ball.mem_nhds (hi1 z hz))).congr_of_eventuallyEq
      (hwev z hz)).contDiffWithinAt
  · obtain ⟨hd, hdb⟩ := hg2 _ (hi2 z hz) z (hi1 z hz)
    refine ⟨hd.congr_of_eventuallyEq (hwev z hz), ?_⟩
    unfold dbarJ at hdb ⊢
    rw [(hwev z hz).fderiv_eq, (hwev z hz).eq_of_nhds]
    exact hdb
  · rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc]
    intro u hu z hz
    have hzW := hK hz
    obtain ⟨s, hs, hsb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds (hi1 z hzW))
    refine ⟨closedBall z s, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hs), ?_⟩
    filter_upwards [hg4 _ (hi2 z hzW) _ hsb (isCompact_closedBall _ _) m u hu] with j hj y hy
    have he : w =ᶠ[𝓝 y] g (i z) := Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsb hy)) (hwN _ (hi2 z hzW))
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hj y hy

end JHolomorphic

open JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → E) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (U k)) (hhol : ∀ k, IsJHolomorphicOn (Jν k) (U k) (v k))
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w W ∧ IsJHolomorphicOn J W w ∧ MapsTo w W O ∧
      TendstoCInftyLocOn (fun j => v (φ j)) w W :=
  exists_subseq_tendstoCInftyLocOn_of_exhaustion_aux J Jν O hJ hJν hconv W hW U hU hUW v hv hhol hbd

end

namespace JHolomorphic

open Filter Topology Set Metric
open scoped ContDiff

/-- `C^∞_loc` compactness of pseudoholomorphic maps for converging almost complex structures on exhausting domains. Let `Jν → J`
in `C^∞_loc(O)`, let `W ⊆ ℂ` be open and let `U k` be open sets such that every compact subset of `W` lies in `U k` for large `k`.
Let `v k` be smooth `Jν k`-holomorphic maps on `U k` whose values and first derivatives are, on every compact subset of `W` and
for large `k`, in a fixed compact subset of `O` and bounded. Then a subsequence converges in `C^∞_loc(W)` to a smooth
`J`-holomorphic map from `W` to `O`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_exhaustion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O)
    (W : Set ℂ) (hW : IsOpen W) (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k))
    (hUW : ∀ K ⊆ W, IsCompact K → ∀ᶠ k in atTop, K ⊆ U k)
    (v : ℕ → ℂ → E) (hv : ∀ k, ContDiffOn ℝ ∞ (v k) (U k)) (hhol : ∀ k, IsJHolomorphicOn (Jν k) (U k) (v k))
    (hbd : ∀ K ⊆ W, IsCompact K → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ O ∧
      ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, v k z ∈ K' ∧ ‖fderiv ℝ (v k) z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → E, ContDiffOn ℝ ∞ w W ∧ IsJHolomorphicOn J W w ∧ MapsTo w W O ∧
      TendstoCInftyLocOn (fun j => v (φ j)) w W := by
  first
  | exact _root_.solution J Jν O hJ hJν hconv W hW U hU hUW v hv hhol hbd
  | (apply _root_.solution <;> assumption)

end JHolomorphic
