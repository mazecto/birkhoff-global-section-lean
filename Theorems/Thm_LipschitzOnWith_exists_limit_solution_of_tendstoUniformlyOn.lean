import Mathlib

section


open Filter Topology Set
open scoped ContDiff NNReal
open scoped NNReal

namespace BA

private theorem gron_tendsto (K M : ℝ) : Tendsto (fun η : ℝ => gronwallBound η K (η + η) M) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun η : ℝ => gronwallBound η K (η + η) M) := by
    unfold gronwallBound
    split_ifs <;> fun_prop
  have h := hc.tendsto 0
  simpa [gronwallBound_ε0_δ0] using h

private theorem cauchy_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {Xs : ℕ → E → E} {S : Set E} {K : ℝ≥0}
    (hL : LipschitzOnWith K X S) (hX : TendstoUniformlyOn Xs X atTop S)
    (x : ℕ → ℝ → E) (hx : ∀ k t, HasDerivAt (x k) (Xs k (x k t)) t) (hxS : ∀ k t, x k t ∈ S)
    (p : E) (h0 : Tendsto (fun k => x k 0) atTop (𝓝 p)) (M : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc 0 M, dist (x m t) (x n t) < ε := by
  have h1 := (gron_tendsto K M).eventually (gt_mem_nhds hε)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h1
  set η := r / 2 with hη
  have hη0 : 0 < η := by positivity
  have hg : gronwallBound η K (η + η) M < ε := hr' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith)
  have hC := h0.cauchySeq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hC η hη0
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hX η hη0)
  refine ⟨max N₁ N₂, fun m hm n hn t ht => ?_⟩
  have hb : ∀ k ≥ max N₁ N₂, ∀ t, dist (Xs k (x k t)) (X (x k t)) ≤ η := fun k hk t => by
    rw [dist_comm]; exact (hN₂ k (le_trans (le_max_right _ _) hk) _ (hxS k t)).le
  have hd := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => X) (s := fun _ => S)
    (f := x m) (g := x n) (f' := fun t => Xs m (x m t)) (g' := fun t => Xs n (x n t))
    (K := K) (εf := η) (εg := η) (δ := η) (a := 0) (b := M)
    (fun _ _ => hL) (fun t _ => (hx m t).continuousAt.continuousWithinAt)
    (fun t _ => (hx m t).hasDerivWithinAt) (fun t _ => hb m hm t) (fun t _ => hxS m t)
    (fun t _ => (hx n t).continuousAt.continuousWithinAt)
    (fun t _ => (hx n t).hasDerivWithinAt) (fun t _ => hb n hn t) (fun t _ => hxS n t)
    (hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)).le t ht
  refine (hd.trans ?_).trans_lt hg
  exact gronwallBound_mono hη0.le (by positivity) K.2 (by linarith [ht.2])

end BA

namespace LipschitzOnWith

private theorem exists_limit_solution_of_tendstoUniformlyOn_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : E → E} {Xs : ℕ → E → E} {S : Set E} {K : ℝ≥0}
    (hL : LipschitzOnWith K X S) (hS : IsClosed S) (hX : TendstoUniformlyOn Xs X atTop S)
    (x : ℕ → ℝ → E) (hx : ∀ k t, HasDerivAt (x k) (Xs k (x k t)) t) (hxS : ∀ k t, x k t ∈ S)
    (p : E) (h0 : Tendsto (fun k => x k 0) atTop (𝓝 p)) :
    ∃ y : ℝ → E, (∀ t, HasDerivAt y (X (y t)) t) ∧ (∀ t, y t ∈ S) ∧ y 0 = p ∧
      TendstoLocallyUniformly x y atTop := by
  have hU : ∀ M : ℝ, 0 ≤ M → UniformCauchySeqOn x atTop (Icc (-M) M) := by
    intro M hM
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N₁, h1⟩ := BA.cauchy_aux hL hX x hx hxS p h0 M hM ε hε
    have hLn : LipschitzOnWith K (fun z => -X z) S := by
      intro a ha b hb
      simpa [edist_neg_neg] using hL ha hb
    have hXn : TendstoUniformlyOn (fun k z => -Xs k z) (fun z => -X z) atTop S := by
      rw [Metric.tendstoUniformlyOn_iff] at hX ⊢
      simpa [dist_neg_neg] using hX
    obtain ⟨N₂, h2⟩ := BA.cauchy_aux hLn hXn (fun k t => x k (-t))
      (fun k t => by simpa [Function.comp_def] using (hx k (-t)).scomp t (hasDerivAt_neg t)) (fun k t => hxS k _) p
      (by simpa using h0) M hM ε hε
    refine ⟨max N₁ N₂, fun m hm n hn t ht => ?_⟩
    rcases le_total 0 t with h | h
    · exact h1 m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn) t ⟨h, ht.2⟩
    · have := h2 m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn) (-t)
        ⟨by linarith, by linarith [ht.1]⟩
      simpa using this
  have hlim : ∀ t, ∃ q, Tendsto (fun k => x k t) atTop (𝓝 q) := fun t =>
    cauchySeq_tendsto_of_complete
      ((hU |t| (abs_nonneg t)).cauchy_map ⟨neg_abs_le t, le_abs_self t⟩)
  choose y hy using hlim
  have hyS : ∀ t, y t ∈ S := fun t => hS.mem_of_tendsto (hy t) (Eventually.of_forall fun k => hxS k t)
  have hUn : ∀ M : ℝ, 0 ≤ M → TendstoUniformlyOn x y atTop (Icc (-M) M) := fun M hM =>
    (hU M hM).tendstoUniformlyOn_of_tendsto fun t _ => hy t
  have hloc : TendstoLocallyUniformly x y atTop := by
    intro u hu t
    refine ⟨Icc (-(|t| + 1)) (|t| + 1), Icc_mem_nhds ?_ ?_, hUn _ (by positivity) u hu⟩
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  have hyc : Continuous y := hloc.continuous
    (Frequently.of_forall fun k => continuous_iff_continuousAt.2 fun t => (hx k t).continuousAt)
  have hder : TendstoLocallyUniformly (fun k t => Xs k (x k t)) (fun t => X (y t)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro t
    have hz : Tendsto (fun q : ℕ × ℝ => x q.1 q.2) (atTop ×ˢ 𝓝 t) (𝓝 (y t)) := by
      refine tendsto_comp_of_locally_uniform_limit (F := fun q : ℕ × ℝ => x q.1) (f := y)
        hyc.continuousAt tendsto_snd ?_
      intro u hu
      obtain ⟨s, hs, he⟩ := hloc u hu t
      exact ⟨s, hs, tendsto_fst.eventually he⟩
    have hz' : Tendsto (fun q : ℕ × ℝ => x q.1 q.2) (atTop ×ˢ 𝓝 t) (𝓝[S] (y t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun q => hxS _ _⟩
    have ha : Tendsto (fun q : ℕ × ℝ => Xs q.1 (x q.1 q.2)) (atTop ×ˢ 𝓝 t) (𝓝 (X (y t))) := by
      refine tendsto_comp_of_locally_uniform_limit_within (F := fun q : ℕ × ℝ => Xs q.1) (f := X)
        (hL.continuousOn _ (hyS t)) hz' ?_
      intro u hu
      exact ⟨S, self_mem_nhdsWithin, tendsto_fst.eventually (hX u hu)⟩
    have hb : Tendsto (fun q : ℕ × ℝ => X (y q.2)) (atTop ×ˢ 𝓝 t) (𝓝 (X (y t))) := by
      have hc : Continuous fun t => X (y t) := hL.continuousOn.comp_continuous hyc hyS
      exact (hc.tendsto t).comp tendsto_snd
    exact (hb.prodMk_nhds ha).mono_right (nhds_le_uniformity _)
  refine ⟨y, fun t => ?_, hyS, tendsto_nhds_unique (hy 0) h0, hloc⟩
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (tendstoLocallyUniformlyOn_univ.2 hder) (Eventually.of_forall fun k t _ => hx k t)
    (fun t _ => hy t) (mem_univ t)

end LipschitzOnWith

open LipschitzOnWith

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : E → E} {Xs : ℕ → E → E} {S : Set E} {K : ℝ≥0}
    (hL : LipschitzOnWith K X S) (hS : IsClosed S) (hX : TendstoUniformlyOn Xs X atTop S)
    (x : ℕ → ℝ → E) (hx : ∀ k t, HasDerivAt (x k) (Xs k (x k t)) t) (hxS : ∀ k t, x k t ∈ S)
    (p : E) (h0 : Tendsto (fun k => x k 0) atTop (𝓝 p)) :
    ∃ y : ℝ → E, (∀ t, HasDerivAt y (X (y t)) t) ∧ (∀ t, y t ∈ S) ∧ y 0 = p ∧
      TendstoLocallyUniformly x y atTop :=
  exists_limit_solution_of_tendstoUniformlyOn_aux hL hS hX x hx hxS p h0

end

open Filter Topology Set
open scoped ContDiff NNReal

namespace LipschitzOnWith

/-- Let `Xs k → X` uniformly on a closed set `S` on which `X` is Lipschitz, and let `x k : ℝ → E` be global
solutions of `x' = Xs k x` with values in `S` and `x k 0 → p`. Then `x k` converges locally uniformly on
`ℝ` to a global solution of `y' = X y` in `S` with `y 0 = p`. -/
theorem exists_limit_solution_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : E → E} {Xs : ℕ → E → E} {S : Set E} {K : ℝ≥0}
    (hL : LipschitzOnWith K X S) (hS : IsClosed S) (hX : TendstoUniformlyOn Xs X atTop S)
    (x : ℕ → ℝ → E) (hx : ∀ k t, HasDerivAt (x k) (Xs k (x k t)) t) (hxS : ∀ k t, x k t ∈ S)
    (p : E) (h0 : Tendsto (fun k => x k 0) atTop (𝓝 p)) :
    ∃ y : ℝ → E, (∀ t, HasDerivAt y (X (y t)) t) ∧ (∀ t, y t ∈ S) ∧ y 0 = p ∧
      TendstoLocallyUniformly x y atTop := by
  first
  | exact _root_.solution hL hS hX x hx hxS p h0
  | (apply _root_.solution <;> assumption)

end LipschitzOnWith
