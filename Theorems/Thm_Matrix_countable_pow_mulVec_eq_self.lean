import Mathlib

section


open Filter Topology Set
open scoped ContDiff

namespace Matrix

private theorem ndg_countable_of_deriv {f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (h : ∀ x ∈ S, f x = c ∧ ∃ f', HasDerivAt f f' x ∧ f' ≠ 0) : S.Countable := by
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    obtain ⟨h1, f', h2, h3⟩ := h x hx
    have h4 : ∀ᶠ z in 𝓝[≠] x, f z ≠ c := h2.eventually_ne h3
    rw [inf_principal_eq_bot]
    filter_upwards [h4] with z hz hzS using hz (h z hzS).1
  exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := S))

/-- traces of elements of finite order -/
private def ndgTraces : Set ℝ := (fun z : ℂ => 2 * z.re) '' {z | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

private theorem ndgTraces_countable : ndgTraces.Countable := by
  refine Countable.image ?_ _
  have : {z : ℂ | ∃ n : ℕ, 0 < n ∧ z ^ n = 1} ⊆
      ⋃ n : ℕ, {z : ℂ | z ∈ Polynomial.nthRoots n (1 : ℂ)} := by
    rintro z ⟨n, hn, hz⟩
    exact mem_iUnion.2 ⟨n, (Polynomial.mem_nthRoots hn).2 hz⟩
  exact (countable_iUnion fun n => (Multiset.finite_toSet _).countable).mono this

private theorem ndg_trace_mem {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {n : ℕ} (hn : 0 < n)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (h : (M ^ n).mulVec v = v) :
    M.trace ∈ ndgTraces ∧ |M.trace| ≤ 2 := by
  have h1 : (M ^ n - 1).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, h, one_mulVec, sub_self]⟩
  set A : Matrix (Fin 2) (Fin 2) ℂ := M.map (algebraMap ℝ ℂ) with hA
  have h2 : (A ^ n - 1).det = 0 := by
    have e : A ^ n - 1 = (algebraMap ℝ ℂ).mapMatrix (M ^ n - 1) := by
      rw [map_sub, map_pow, map_one]; rfl
    rw [e, ← RingHom.map_det, h1, map_zero]
  have h3 : (1 : ℂ) ∈ spectrum ℂ (A ^ n) := by
    rw [spectrum.mem_iff, map_one, isUnit_iff_isUnit_det, ← neg_sub, det_neg, h2]
    simp
  rw [spectrum.map_pow_of_pos A hn] at h3
  obtain ⟨z, hz, hz1⟩ := h3
  simp only at hz1
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two] at hz
  have hAt : A.trace = (M.trace : ℂ) := by simp [hA, trace_fin_two]
  have hAd : A.det = 1 := by
    have : A.det = algebraMap ℝ ℂ M.det := (RingHom.map_det _ _).symm
    rw [this, hdet, map_one]
  have hz2 : z ^ 2 - (M.trace : ℂ) * z + 1 = 0 := by
    simpa [Polynomial.IsRoot, hAt, hAd] using hz
  have hnz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz1 hn.ne'
  have hc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnz]; simp
  have hz0 : z ≠ 0 := by rintro rfl; simp at hnz
  have ht : (M.trace : ℂ) = ((2 * z.re : ℝ) : ℂ) := by
    have h5 : (M.trace : ℂ) = z + (starRingEnd ℂ) z := by
      apply mul_right_cancel₀ hz0
      linear_combination -hz2 - hc
    rw [h5, Complex.add_conj]
  have ht' : M.trace = 2 * z.re := by exact_mod_cast ht
  refine ⟨⟨z, ⟨n, hn, hz1⟩, ht'.symm⟩, ?_⟩
  rw [ht', abs_mul, abs_two]
  have := Complex.abs_re_le_norm z
  linarith

private theorem countable_pow_mulVec_eq_self_aux (M K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ ε, (M ε).det = 1) (hK : ∀ ε, (K ε).PosDef)
    (hM : ∀ (ε : ℝ) (i j : Fin 2), HasDerivAt (fun e => M e i j)
      ((M ε * !![0, -1; 1, 0] * K ε : Matrix (Fin 2) (Fin 2) ℝ) i j) ε) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (M ε ^ n).mulVec v = v}.Countable := by
  set D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε => M ε * !![0, -1; 1, 0] * K ε with hD
  set A : ℝ → Set ℝ := fun c => {ε | (M ε).trace = c ∧ D ε 0 0 + D ε 1 1 ≠ 0}
  set B : Set ℝ := {ε | M ε 1 0 = 0 ∧ D ε 1 0 ≠ 0}
  have hA : ∀ c, (A c).Countable := fun c =>
    ndg_countable_of_deriv (f := fun e => M e 0 0 + M e 1 1) (c := c) fun x hx =>
      ⟨by simpa [trace_fin_two] using hx.1, _, (hM x 0 0).add (hM x 1 1), hx.2⟩
  have hB : B.Countable :=
    ndg_countable_of_deriv (f := fun e => M e 1 0) (c := 0) fun x hx => ⟨hx.1, _, hM x 1 0, hx.2⟩
  refine ((ndgTraces_countable.biUnion fun c _ => hA c).union hB).mono ?_
  rintro ε ⟨n, hn, v, hv, h⟩
  obtain ⟨h1, h2⟩ := ndg_trace_mem (hdet ε) hn hv h
  by_cases ht : D ε 0 0 + D ε 1 1 = 0
  swap
  · exact Or.inl (mem_biUnion h1 ⟨rfl, ht⟩)
  right
  have hs : K ε 1 0 = K ε 0 1 := by simpa using (hK ε).1.apply 0 1
  have hp : 0 < K ε 0 0 := (hK ε).diag_pos
  have hr : 0 < K ε 1 1 := (hK ε).diag_pos
  have hdK := (hK ε).det_pos
  have hd := hdet ε
  rw [det_fin_two] at hdK hd
  rw [trace_fin_two] at h2
  have e00 : D ε 0 0 = M ε 0 1 * K ε 0 0 - M ε 0 0 * K ε 1 0 := by
    simp [hD, mul_apply, Fin.sum_univ_two]; ring
  have e11 : D ε 1 1 = M ε 1 1 * K ε 0 1 - M ε 1 0 * K ε 1 1 := by
    simp [hD, mul_apply, Fin.sum_univ_two]; ring
  have e10 : D ε 1 0 = M ε 1 1 * K ε 0 0 - M ε 1 0 * K ε 1 0 := by
    simp [hD, mul_apply, Fin.sum_univ_two]; ring
  rw [e00, e11] at ht
  rw [hs] at ht hdK e10
  change M ε 1 0 = 0 ∧ D ε 1 0 ≠ 0
  rw [e10]
  generalize M ε 0 0 = a at *
  generalize M ε 0 1 = b at *
  generalize M ε 1 0 = c at *
  generalize M ε 1 1 = d at *
  generalize K ε 0 0 = p at *
  generalize K ε 0 1 = q at *
  generalize K ε 1 1 = r at *
  have h4 : (a - d) ^ 2 + 4 * (b * c) ≤ 0 := by
    have : (a + d) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    nlinarith
  have e : b * p - c * r = (a - d) * q := by linarith
  have h5 : (b * p - c * r) ^ 2 = (a - d) ^ 2 * q ^ 2 := by rw [e]; ring
  have h6 : (a - d) ^ 2 * q ^ 2 ≤ -(4 * (b * c)) * q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
  have hbc : 0 ≤ b * c := by
    by_contra hneg
    push Not at hneg
    have : 0 < -(b * c) * (p * r - q * q) := mul_pos (by linarith) hdK
    nlinarith [sq_nonneg (b * p + c * r)]
  have had : a = d := by
    have : (a - d) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have hbc0 : b * c = 0 := le_antisymm (by nlinarith [sq_nonneg (a - d)]) hbc
  have hc : c = 0 := by
    rw [had, sub_self, zero_mul] at e
    have h7 : c * c * r = 0 := by
      have : c * (b * p - c * r) = 0 := by rw [e, mul_zero]
      linear_combination p * hbc0 - this
    have := (mul_eq_zero.1 h7).resolve_right hr.ne'
    exact mul_self_eq_zero.1 this
  refine ⟨hc, ?_⟩
  rw [hc, zero_mul, sub_zero]
  refine mul_ne_zero ?_ hp.ne'
  rintro rfl
  rw [hc] at hd
  simp at hd

end Matrix

open Matrix

private theorem solution (M K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ ε, (M ε).det = 1) (hK : ∀ ε, (K ε).PosDef)
    (hM : ∀ (ε : ℝ) (i j : Fin 2), HasDerivAt (fun e => M e i j)
      ((M ε * !![0, -1; 1, 0] * K ε : Matrix (Fin 2) (Fin 2) ℝ) i j) ε) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (M ε ^ n).mulVec v = v}.Countable :=
  countable_pow_mulVec_eq_self_aux M K hdet hK hM

end

open Filter Topology Set
open scoped ContDiff

namespace Matrix

/-- Let `M(ε)` be a path in `SL(2, ℝ)` with `M' = M J K`, where `J = !![0, -1; 1, 0]` and `K(ε)` is symmetric
and positive definite. Then `M(ε)` has an iterate with a nonzero fixed vector for only countably many `ε`. -/
theorem countable_pow_mulVec_eq_self (M K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ ε, (M ε).det = 1) (hK : ∀ ε, (K ε).PosDef)
    (hM : ∀ (ε : ℝ) (i j : Fin 2), HasDerivAt (fun e => M e i j)
      ((M ε * !![0, -1; 1, 0] * K ε : Matrix (Fin 2) (Fin 2) ℝ) i j) ε) :
    {ε : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (M ε ^ n).mulVec v = v}.Countable := by
  first
  | exact _root_.solution M K hdet hK hM
  | (apply _root_.solution <;> assumption)

end Matrix
