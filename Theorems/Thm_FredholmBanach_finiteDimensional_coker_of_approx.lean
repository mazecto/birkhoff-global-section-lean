import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient

section




namespace FredholmBanach

open Filter Topology

private theorem finiteDimensional_coker_of_approx_aux {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : X →L[ℝ] Y) (hT : IsClosed (Set.range T))
    (K : Y →L[ℝ] Z) (hK : IsCompactOperator K) (C : ℝ)
    (h : ∀ y : Y, ∃ x : X, ‖T x - y‖ ≤ ‖y‖ / 8 + C * ‖K y‖) :
    FiniteDimensional ℝ (Y ⧸ T.range) := by
  have hcl : IsClosed (T.range : Set Y) := by
    have e : (T.range : Set Y) = Set.range T := by ext y; simp
    rw [e]; exact hT
  haveI : IsClosed (T.range : Set Y) := hcl
  by_contra hfin
  -- a bounded separated sequence in the quotient
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 1 < ‖c‖ ∧ ‖c‖ < 3 / 2 := ⟨5 / 4, by norm_num, by norm_num⟩
  obtain ⟨f, hf1, hf2⟩ := exists_seq_norm_le_one_le_norm_sub' (𝕜 := ℝ) (E := Y ⧸ T.range)
    hc.1 hc.2 hfin
  have hlift : ∀ n, ∃ y : Y, (Submodule.Quotient.mk y : Y ⧸ T.range) = f n ∧ ‖y‖ < 2 := by
    intro n
    obtain ⟨y, hy, hy2⟩ := Submodule.Quotient.norm_mk_lt (S := T.range) (f n)
      (ε := 1 / 2) (by norm_num)
    exact ⟨y, hy, by linarith [hf1 n]⟩
  choose y hy hy2 using hlift
  -- the images under `K` have a Cauchy subsequence
  have hcomp : IsCompact (closure (K '' Metric.closedBall 0 2)) :=
    hK.isCompact_closure_image_closedBall 2
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun n => K (y n)) fun n =>
    subset_closure ⟨y n, by simpa using (hy2 n).le, rfl⟩
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (1 / (4 * (|C| + 1))) (by positivity)
  have h1 := hN (N + 1) (Nat.le_succ N)
  set d : Y := y (φ (N + 1)) - y (φ N) with hd
  have hKd : ‖K d‖ < 1 / (4 * (|C| + 1)) := by
    rw [hd, map_sub, ← dist_eq_norm]; exact h1
  obtain ⟨x, hx⟩ := h d
  have hne : φ (N + 1) ≠ φ N := (hφ (Nat.lt_succ_self N)).ne'
  have hsep : 1 ≤ ‖f (φ (N + 1)) - f (φ N)‖ := hf2 hne
  have hq : f (φ (N + 1)) - f (φ N) = Submodule.Quotient.mk (d - T x) := by
    have h0 : (Submodule.Quotient.mk (T x) : Y ⧸ T.range) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_sub, h0, sub_zero, hd, Submodule.Quotient.mk_sub, hy, hy]
  have h2 : ‖f (φ (N + 1)) - f (φ N)‖ ≤ ‖d - T x‖ := by
    rw [hq]; exact Submodule.Quotient.norm_mk_le _ _
  have h3 : ‖d‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith [hy2 (φ (N + 1)), hy2 (φ N)])
  have h4 : C * ‖K d‖ ≤ 1 / 4 := by
    calc C * ‖K d‖ ≤ (|C| + 1) * ‖K d‖ := by
          gcongr; linarith [le_abs_self C]
      _ ≤ (|C| + 1) * (1 / (4 * (|C| + 1))) := by gcongr
      _ = 1 / 4 := by field_simp
  rw [norm_sub_rev] at hx
  linarith

end FredholmBanach

open FredholmBanach

private theorem solution {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : X →L[ℝ] Y) (hT : IsClosed (Set.range T))
    (K : Y →L[ℝ] Z) (hK : IsCompactOperator K) (C : ℝ)
    (h : ∀ y : Y, ∃ x : X, ‖T x - y‖ ≤ ‖y‖ / 8 + C * ‖K y‖) :
    FiniteDimensional ℝ (Y ⧸ T.range) :=
  finiteDimensional_coker_of_approx_aux T hT K hK C h

end

namespace FredholmBanach

/-- **Approximate solvability modulo a compact operator gives finite codimension.** Let `T : X → Y` be a continuous
linear map of real Banach spaces with closed range and `K : Y → Z` a compact operator. If every `y : Y` admits `x : X`
with `‖T x - y‖ ≤ ‖y‖ / 8 + C ‖K y‖`, then the range of `T` has finite codimension. -/
theorem finiteDimensional_coker_of_approx {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : X →L[ℝ] Y) (hT : IsClosed (Set.range T))
    (K : Y →L[ℝ] Z) (hK : IsCompactOperator K) (C : ℝ)
    (h : ∀ y : Y, ∃ x : X, ‖T x - y‖ ≤ ‖y‖ / 8 + C * ‖K y‖) :
    FiniteDimensional ℝ (Y ⧸ T.range) := by
  first
  | exact _root_.solution T hT K hK C h
  | (apply _root_.solution <;> assumption)

end FredholmBanach
