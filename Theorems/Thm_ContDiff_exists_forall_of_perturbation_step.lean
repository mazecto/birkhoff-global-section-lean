import Mathlib

section


open Filter Topology Set
open scoped ContDiff

namespace ContDiff

private theorem exists_forall_of_perturbation_step_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B F : Set E} (hB : IsCompact B) (Q U : ℕ → (E → ℝ) → Prop)
    (hQ : ∀ n h, Q n h → ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      ∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0)
    (hopen : ∀ n h, Q n h → ∃ δ > 0, ∃ N : ℕ, ∀ h' : E → ℝ, ContDiff ℝ ∞ h' →
      (∀ y ∉ B, h' y = 0) →
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ) → U n h')
    (hstep : ∀ n h, Q n h → ∀ δ > 0, ∀ N : ℕ, ∃ h', Q (n + 1) h' ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ)
    {h₀ : E → ℝ} (h0 : Q 0 h₀) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      (∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0) ∧ (∀ n, U n h) ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h z - h₀ z) y‖ ≤ δ := by
  let good : ℕ → (E → ℝ) → ℝ → ℕ → Prop := fun n h d M => Q n h ∧ 0 < d ∧
    ∀ h' : E → ℝ, ContDiff ℝ ∞ h' → (∀ y ∉ B, h' y = 0) →
      (∀ m ≤ M, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ d) → U n h'
  have mk : ∀ n h, Q n h → ∀ e > 0, ∀ M₀ : ℕ, ∃ d M, good n h d M ∧ d ≤ e ∧ M₀ ≤ M := by
    intro n h hh e he M₀
    obtain ⟨d, hd, M, hM⟩ := hopen n h hh
    exact ⟨min d e, max M M₀, ⟨hh, lt_min hd he, fun h' a b c => hM h' a b fun m hm y =>
      (c m (hm.trans (le_max_left _ _)) y).trans (min_le_left _ _)⟩, min_le_right _ _,
      le_max_right _ _⟩
  obtain ⟨d0, M0, g0, hd0, hM0⟩ := mk 0 h₀ h0 δ hδ N
  have next : ∀ n (p : {p : (E → ℝ) × ℝ × ℕ // good n p.1 p.2.1 p.2.2}),
      ∃ q : {p : (E → ℝ) × ℝ × ℕ // good (n + 1) p.1 p.2.1 p.2.2},
        q.1.2.1 ≤ p.1.2.1 / 2 ∧ p.1.2.2 + 1 ≤ q.1.2.2 ∧
        ∀ m ≤ p.1.2.2, ∀ y, ‖iteratedFDeriv ℝ m (fun z => q.1.1 z - p.1.1 z) y‖ ≤ p.1.2.1 / 2 := by
    rintro n ⟨⟨h, d, M⟩, hp⟩
    obtain ⟨h', q1, q2⟩ := hstep n h hp.1 (d / 2) (half_pos hp.2.1) M
    obtain ⟨d', M', g', a, b⟩ := mk (n + 1) h' q1 (d / 2) (half_pos hp.2.1) (M + 1)
    exact ⟨⟨⟨h', d', M'⟩, g'⟩, a, b, q2⟩
  choose nx nx1 nx2 nx3 using next
  let S : ∀ n, {p : (E → ℝ) × ℝ × ℕ // good n p.1 p.2.1 p.2.2} := fun n =>
    Nat.rec ⟨⟨h₀, d0, M0⟩, g0⟩ (fun n p => nx n p) n
  set H : ℕ → E → ℝ := fun n => (S n).1.1 with hH
  set D : ℕ → ℝ := fun n => (S n).1.2.1 with hD
  set M : ℕ → ℕ := fun n => (S n).1.2.2 with hM
  have hgood : ∀ n, good n (H n) (D n) (M n) := fun n => (S n).2
  have D1 : ∀ n, D (n + 1) ≤ D n / 2 := fun n => nx1 n (S n)
  have M1 : ∀ n, M n + 1 ≤ M (n + 1) := fun n => nx2 n (S n)
  have H1 : ∀ n, ∀ m ≤ M n, ∀ y, ‖iteratedFDeriv ℝ m (fun z => H (n + 1) z - H n z) y‖ ≤ D n / 2 :=
    fun n => nx3 n (S n)
  have Dg : ∀ n j, D (n + j) ≤ D n * (1 / 2) ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      have := D1 (n + j)
      rw [pow_succ, ← add_assoc]; linarith
  have Mm : Monotone M := monotone_nat_of_le_succ fun n => (Nat.le_succ _).trans (M1 n)
  have Mn : ∀ n, n ≤ M n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (M1 n)
  have sH : ∀ n, ContDiff ℝ ∞ (H n) := fun n => (hQ n _ (hgood n).1).1
  have zH : ∀ n, ∀ y ∉ B, H n y = 0 := fun n => (hQ n _ (hgood n).1).2.1
  have fH : ∀ n, ∀ y ∈ F, H n y = 0 ∧ fderiv ℝ (H n) y = 0 := fun n => (hQ n _ (hgood n).1).2.2
  let d : ℕ → E → ℝ := fun j z => H (j + 1) z - H j z
  have sd : ∀ j, ContDiff ℝ ∞ (d j) := fun j => by
    have := (sH (j + 1)).sub (sH j); exact this
  have bd : ∀ m j, ∃ C, ∀ y, ‖iteratedFDeriv ℝ m (d j) y‖ ≤ C := by
    intro m j
    have hc : HasCompactSupport (d j) := HasCompactSupport.intro hB fun y hy => by
      simp [d, zH _ y hy]
    exact (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
      ((sd j).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose Cb hCb using bd
  have geo : ∀ n, HasSum (fun j => D n / 2 * (1 / 2 : ℝ) ^ j) (D n) := fun n => by
    have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (D n / 2)
    have e : D n / 2 * (1 - 1 / 2 : ℝ)⁻¹ = D n := by norm_num
    rwa [e] at this
  have dgeo : ∀ n j, ∀ m ≤ M n, ∀ y, ‖iteratedFDeriv ℝ m (d (n + j)) y‖ ≤
      D n / 2 * (1 / 2 : ℝ) ^ j := fun n j m hm y => by
    refine (H1 (n + j) m (hm.trans (Mm (Nat.le_add_right _ _))) y).trans ?_
    have := Dg n j; linarith
  -- one summable majorant for each tail and each order
  have maj : ∀ n m, ∃ v : ℕ → ℝ, Summable v ∧ ∀ j y, ‖iteratedFDeriv ℝ m (d (n + j)) y‖ ≤ v j := by
    intro n m
    refine ⟨fun j => if m ≤ j then D 0 / 2 * (1 / 2 : ℝ) ^ (n + j) else Cb m (n + j), ?_, ?_⟩
    · have h1 : Summable fun j => D 0 / 2 * (1 / 2 : ℝ) ^ (n + j) := by
        have := (geo 0).summable.comp_injective (add_right_injective n)
        exact this
      refine (summable_nat_add_iff m).1 (((summable_nat_add_iff m).2 h1).congr fun j => ?_)
      simp
    · intro j y
      dsimp only
      split_ifs with h
      · refine (H1 (n + j) m ((h.trans (Nat.le_add_left _ _)).trans (Mn _)) y).trans ?_
        have := Dg 0 (n + j); rw [zero_add] at this; linarith
      · exact hCb _ _ _
  choose v hv1 hv2 using maj
  have tail_smooth : ∀ n, ContDiff ℝ ∞ fun y => ∑' j, d (n + j) y := fun n =>
    contDiff_tsum (N := ⊤) (v := fun m => v n m) (fun j => sd _) (fun m _ => hv1 n m)
      fun m j y _ => hv2 n m j y
  have tail_it : ∀ n m y, iteratedFDeriv ℝ m (fun y => ∑' j, d (n + j) y) y =
      ∑' j, iteratedFDeriv ℝ m (d (n + j)) y := fun n m y =>
    iteratedFDeriv_tsum_apply (N := ⊤) (v := fun m => v n m) (fun j => sd _) (fun m _ => hv1 n m)
      (fun m j y _ => hv2 n m j y) (k := m) le_top y
  have tail_le : ∀ n, ∀ m ≤ M n, ∀ y, ‖iteratedFDeriv ℝ m (fun y => ∑' j, d (n + j) y) y‖ ≤ D n :=
    fun n m hm y => by
      rw [tail_it]
      exact tsum_of_norm_bounded (geo n) fun j => dgeo n j m hm y
  have sumd : ∀ y, Summable fun j => d j y := fun y => by
    refine Summable.of_norm_bounded (hv1 0 0) fun j => ?_
    have := hv2 0 0 j y
    rwa [norm_iteratedFDeriv_zero, zero_add] at this
  let h : E → ℝ := fun y => h₀ y + ∑' j, d (0 + j) y
  have tele : ∀ n y, H n y = h₀ y + ∑ j ∈ Finset.range n, d j y := by
    intro n y
    rw [Finset.sum_range_sub (fun j => H j y)]
    change H n y = H 0 y + (H n y - H 0 y); ring
  have hsub : ∀ n, (fun z => h z - H n z) = fun y => ∑' j, d (n + j) y := by
    intro n; funext y
    have := (sumd y).sum_add_tsum_nat_add n
    simp only [h, tele n y, zero_add, ← this]
    simp only [add_comm _ n]; ring
  have sh : ContDiff ℝ ∞ h := (sH 0).add (tail_smooth 0)
  have zh : ∀ y ∉ B, h y = 0 := fun y hy => by
    have : ∀ j, d (0 + j) y = 0 := fun j => by simp [d, zH _ y hy]
    simp only [h, this, tsum_zero, add_zero]; exact zH 0 y hy
  have D0 : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => D 0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (D 0)
    refine squeeze_zero (fun n => (hgood n).2.1.le) (fun n => ?_) h1
    have := Dg 0 n; rwa [zero_add] at this
  refine ⟨h, sh, zh, fun y hy => ⟨?_, ?_⟩, fun n => ?_, fun m hm y => ?_⟩
  · have : ∀ j, d (0 + j) y = 0 := fun j => by simp [d, (fH _ y hy).1]
    simp only [h, this, tsum_zero, add_zero]; exact (fH 0 y hy).1
  · have hle : ∀ᶠ n in atTop, ‖fderiv ℝ h y‖ ≤ D n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := tail_le n 1 (hn.trans (Mn n)) y
      rw [← hsub n, norm_iteratedFDeriv_one] at h1
      have h2 : fderiv ℝ (fun z => h z - H n z) y = fderiv ℝ h y := by
        have := ((sh.differentiable (by simp) y).hasFDerivAt.sub
          ((sH n).differentiable (by simp) y).hasFDerivAt).fderiv
        rw [(fH n y hy).2, sub_zero] at this
        exact this
      rwa [h2] at h1
    exact norm_le_zero_iff.1 (ge_of_tendsto D0 hle)
  · refine (hgood n).2.2 h sh zh fun m hm y => ?_
    rw [hsub n]; exact tail_le n m hm y
  · have := tail_le 0 m (hm.trans hM0) y
    rw [← hsub 0] at this
    exact this.trans hd0

end ContDiff

open ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B F : Set E} (hB : IsCompact B) (Q U : ℕ → (E → ℝ) → Prop)
    (hQ : ∀ n h, Q n h → ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      ∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0)
    (hopen : ∀ n h, Q n h → ∃ δ > 0, ∃ N : ℕ, ∀ h' : E → ℝ, ContDiff ℝ ∞ h' →
      (∀ y ∉ B, h' y = 0) →
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ) → U n h')
    (hstep : ∀ n h, Q n h → ∀ δ > 0, ∀ N : ℕ, ∃ h', Q (n + 1) h' ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ)
    {h₀ : E → ℝ} (h0 : Q 0 h₀) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      (∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0) ∧ (∀ n, U n h) ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h z - h₀ z) y‖ ≤ δ :=
  exists_forall_of_perturbation_step_aux hB Q U hQ hopen hstep h0 hδ N

end

open Filter Topology Set
open scoped ContDiff

namespace ContDiff

/-- Successive conditions on smooth functions that vanish off a compact set `B` and vanish to first order
on a set `F`. Let `Q n`, `U n` be conditions on functions such that every `h` with `Q n h` is of this kind,
`U n` holds for all functions vanishing off `B` that are close to such an `h` in some `C^N` norm, and every
`h` with `Q n h` has `C^N`-close functions satisfying `Q (n + 1)`, for every `N`. Then near every `h₀` with
`Q 0 h₀`, in any `C^N` norm, there is a function of this kind satisfying all conditions `U n`. -/
theorem exists_forall_of_perturbation_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B F : Set E} (hB : IsCompact B) (Q U : ℕ → (E → ℝ) → Prop)
    (hQ : ∀ n h, Q n h → ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      ∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0)
    (hopen : ∀ n h, Q n h → ∃ δ > 0, ∃ N : ℕ, ∀ h' : E → ℝ, ContDiff ℝ ∞ h' →
      (∀ y ∉ B, h' y = 0) →
      (∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ) → U n h')
    (hstep : ∀ n h, Q n h → ∀ δ > 0, ∀ N : ℕ, ∃ h', Q (n + 1) h' ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h' z - h z) y‖ ≤ δ)
    {h₀ : E → ℝ} (h0 : Q 0 h₀) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ (∀ y ∉ B, h y = 0) ∧
      (∀ y ∈ F, h y = 0 ∧ fderiv ℝ h y = 0) ∧ (∀ n, U n h) ∧
      ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m (fun z => h z - h₀ z) y‖ ≤ δ := by
  first
  | exact _root_.solution hB Q U hQ hopen hstep h0 hδ N
  | (apply _root_.solution <;> assumption)

end ContDiff
