import Mathlib

section


open Set Filter Topology
open scoped ContDiff

namespace StarShapedLevel

private theorem exists_contDiff_eventuallyEq_add_one_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 := by
  classical
  -- uniqueness along rays
  have huniq : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r • x ∈ S → r = 1 := by
    intro x hx r hr hrx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    exact (hray x hx0).unique ⟨hr, hrx⟩ ⟨one_pos, by simpa using hx⟩
  -- the good set in scale and point
  let W : Set (ℝ × E) := {p | p.1 • p.2 ∈ U ∧ 0 < fderiv ℝ F (p.1 • p.2) p.2}
  have hsm : Continuous (fun p : ℝ × E => p.1 • p.2) := continuous_fst.smul continuous_snd
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun p : ℝ × E => fderiv ℝ F (p.1 • p.2) p.2)
        ((fun p : ℝ × E => p.1 • p.2) ⁻¹' U) := by
      have := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp hsm.continuousOn
        (fun p hp => hp)
      exact this.clm_apply continuous_snd.continuousOn
    exact hc.isOpen_inter_preimage (hU.preimage hsm) isOpen_Ioi
  have h1W : ({1} : Set ℝ) ×ˢ S ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [mem_singleton_iff] at ht
    simp only at ht hx
    subst ht
    exact ⟨by simpa using hSU hx, by simpa using htr x hx⟩
  obtain ⟨A, B, hA, hB, h1A, hSB, hAB⟩ := generalized_tube_lemma isCompact_singleton hS hW h1W
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.1 hA 1 (h1A rfl)
  -- shrink δ
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgood : ∀ x ∈ S, ∀ t : ℝ, |t - 1| ≤ η → t • x ∈ U ∧ 0 < fderiv ℝ F (t • x) x := by
    intro x hx t ht
    exact hAB (show (t, x) ∈ A ×ˢ B from
      ⟨hδA (by rw [Metric.mem_ball, Real.dist_eq]; linarith), hSB hx⟩)
  -- sign of F near S
  have hmono : ∀ x ∈ S, StrictMonoOn (fun t : ℝ => F (t • x)) (Icc (1 - η) (1 + η)) := by
    intro x hx
    have hd : ∀ t ∈ Icc (1 - η) (1 + η), HasDerivAt (fun t : ℝ => F (t • x))
        (fderiv ℝ F (t • x) x) t := by
      intro t ht
      have hg := hgood x hx t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h1 : HasFDerivAt F (fderiv ℝ F (t • x)) (t • x) :=
        ((hF.contDiffAt (hU.mem_nhds hg.1)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      exact h1.comp_hasDerivAt t h2
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact (hgood x hx t (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)).2
  -- the inner and outer closed sets
  have hK : ∀ a b : ℝ, IsCompact ((fun p : ℝ × E => p.1 • p.2) '' (Icc a b ×ˢ S)) :=
    fun a b => (isCompact_Icc.prod hS).image hsm
  let Cin : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Icc 0 1 ×ˢ S)
  let Cin' : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Icc 0 (1 - η) ×ˢ S)
  have hray' : ∀ y : E, y ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∃ x ∈ S, y = t • x := by
    intro y hy
    obtain ⟨r, ⟨hr, hrS⟩, -⟩ := hray y hy
    exact ⟨r⁻¹, inv_pos.2 hr, _, hrS, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
  have hinj : ∀ x ∈ S, ∀ x' ∈ S, ∀ t t' : ℝ, 0 < t → 0 < t' → t • x = t' • x' → t = t' ∧ x = x' := by
    intro x hx x' hx' t t' ht ht' h
    have h1 : x = (t⁻¹ * t') • x' := by
      rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have h2 := huniq x' hx' (t⁻¹ * t') (by positivity) (h1 ▸ hx)
    refine ⟨?_, by rw [h1, h2, one_smul]⟩
    field_simp at h2
    linarith
  -- zero has a neighbourhood in the inner part
  have hSne : ∀ x ∈ S, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  -- outer set
  let Cout : Set E := {y | y ≠ 0 ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ S, y = t • x → 1 + η ≤ t}
  -- open neighbourhood of S
  let N : Set E := {y | ∃ t : ℝ, |t - 1| < η ∧ ∃ x ∈ S, y = t • x}
  -- radius function
  choose! ρ hρ using hray'
  have hρS : ∀ y ≠ 0, ∃ x ∈ S, y = ρ y • x := fun y hy => (hρ y hy).2
  have hρeq : ∀ t : ℝ, 0 < t → ∀ x ∈ S, ρ (t • x) = t := by
    intro t ht x hx
    have hne : t • x ≠ 0 := smul_ne_zero ht.ne' (hSne x hx)
    obtain ⟨x', hx', he⟩ := hρS _ hne
    exact ((hinj x hx x' hx' t _ ht (hρ _ hne).1 he).1).symm
  -- sublevel sets of ρ are closed, superlevel sets too
  have hle : ∀ a : ℝ, 0 ≤ a → IsClosed {y : E | y = 0 ∨ ρ y ≤ a} := by
    intro a ha
    by_cases hSe : S = ∅
    · convert isClosed_univ (X := E)
      ext y
      simp only [mem_setOf_eq, mem_univ, iff_true]
      by_contra hcon
      push_neg at hcon
      obtain ⟨x, hx, -⟩ := hρS y hcon.1
      simp [hSe] at hx
    have hSn : S.Nonempty := nonempty_iff_ne_empty.2 hSe
    have : {y : E | y = 0 ∨ ρ y ≤ a} = (fun p : ℝ × E => p.1 • p.2) '' (Icc 0 a ×ˢ S) := by
      ext y
      constructor
      · rintro hy
        by_cases hy0 : y = 0
        · obtain ⟨x, hx⟩ := hSn
          exact ⟨(0, x), ⟨⟨le_rfl, ha⟩, hx⟩, by simp [hy0]⟩
        · obtain ⟨x, hx, he⟩ := hρS y hy0
          exact ⟨(ρ y, x), ⟨⟨(hρ y hy0).1.le, hy.resolve_left hy0⟩, hx⟩, he.symm⟩
      · rintro ⟨⟨t, x⟩, ⟨⟨ht0, hta⟩, hx⟩, rfl⟩
        rcases ht0.eq_or_lt with h | h
        · left
          have h' : t = 0 := h.symm
          simp [h']
        · right; rw [hρeq t h x hx]; exact hta
    rw [this]
    exact (hK 0 a).isClosed
  have hlt : ∀ a : ℝ, 0 < a → IsOpen {y : E | y = 0 ∨ ρ y < a} := by
    intro a ha
    -- complement is the image of [1,∞) × (a • S); use inversion through norms
    by_cases hSe : S = ∅
    · convert isOpen_univ (X := E)
      ext y
      simp only [mem_setOf_eq, mem_univ, iff_true]
      by_contra hcon
      push_neg at hcon
      obtain ⟨x, hx, -⟩ := hρS y hcon.1
      simp [hSe] at hx
    rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
    intro u y hu huy
    have hu0 : ∀ n, u n ≠ 0 ∧ a ≤ ρ (u n) := fun n => by
      have := hu n
      simp only [mem_compl_iff, mem_setOf_eq, not_or, not_lt] at this
      exact this
    choose x hx hxe using fun n => hρS (u n) (hu0 n).1
    obtain ⟨x₀, hx₀, ψ, hψ, hψx⟩ := hS.tendsto_subseq hx
    have hu' := huy.comp hψ.tendsto_atTop
    -- norms
    have hnx : Tendsto (fun n => ‖x (ψ n)‖) atTop (𝓝 ‖x₀‖) := hψx.norm
    have hnx0 : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 (hSne x₀ hx₀)
    have hρt : Tendsto (fun n => ρ (u (ψ n))) atTop (𝓝 (‖y‖ / ‖x₀‖)) := by
      refine (hu'.norm.div hnx hnx0).congr fun n => ?_
      have h1 : ‖u (ψ n)‖ = ρ (u (ψ n)) * ‖x (ψ n)‖ := by
        conv_lhs => rw [hxe (ψ n)]
        rw [norm_smul, Real.norm_of_nonneg (hρ _ (hu0 _).1).1.le]
      show ‖u (ψ n)‖ / ‖x (ψ n)‖ = ρ (u (ψ n))
      rw [h1, mul_div_assoc, div_self (norm_ne_zero_iff.2 (hSne _ (hx _))), mul_one]
    have hay : a ≤ ‖y‖ / ‖x₀‖ := ge_of_tendsto' hρt fun n => (hu0 _).2
    have hye : y = (‖y‖ / ‖x₀‖) • x₀ :=
      tendsto_nhds_unique hu' ((hρt.smul hψx).congr fun n => (hxe (ψ n)).symm)
    simp only [mem_compl_iff, mem_setOf_eq, not_or, not_lt]
    have hp : 0 < ‖y‖ / ‖x₀‖ := ha.trans_le hay
    refine ⟨?_, ?_⟩
    · rw [hye]; exact smul_ne_zero hp.ne' (hSne _ hx₀)
    · rw [hye, hρeq _ hp x₀ hx₀]; exact hay
  -- a cutoff
  have hN1 : IsClosed {y : E | (y = 0 ∨ ρ y ≤ 1 + η / 2) ∧ ¬ (y = 0 ∨ ρ y < 1 - η / 2)} :=
    (hle _ (by linarith)).inter (hlt _ (by linarith)).isClosed_compl
  have hN2 : IsOpen {y : E | (y = 0 ∨ ρ y < 1 + η) ∧ ¬ (y = 0 ∨ ρ y ≤ 1 - η)} :=
    (hlt _ (by linarith)).inter (hle _ (by linarith)).isOpen_compl
  obtain ⟨χ, hχs', hχr, hχsupp, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ E) hN2 hN1 (by
    rintro y ⟨h1, h2⟩
    push_neg at h2
    refine ⟨Or.inr (by have := h1.resolve_left h2.1; linarith), ?_⟩
    push_neg
    exact ⟨h2.1, by linarith [h2.2]⟩)
  have hχs : ContDiff ℝ ∞ χ := hχs'.contDiff
  let G : E → ℝ := fun y => if y = 0 ∨ ρ y < 1 then -1 else 1
  let H : E → ℝ := fun y => 1 + (χ y * F y + (1 - χ y) * G y)
  have hS1 : ∀ y, y ∈ S ↔ y ≠ 0 ∧ ρ y = 1 := by
    intro y
    constructor
    · intro hy
      refine ⟨hSne y hy, ?_⟩
      have := hρeq 1 one_pos y hy
      rwa [one_smul] at this
    · rintro ⟨hy0, hy⟩
      obtain ⟨x, hx, he⟩ := hρS y hy0
      rw [hy, one_smul] at he
      exact he ▸ hx
  -- near points of S the cutoff is one
  have hnear : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1 := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := (hS1 x).1 hx
    have ho : IsOpen {y : E | (y = 0 ∨ ρ y < 1 + η / 2) ∧ ¬ (y = 0 ∨ ρ y ≤ 1 - η / 2)} :=
      (hlt _ (by linarith)).inter (hle _ (by linarith)).isOpen_compl
    filter_upwards [ho.mem_nhds ⟨Or.inr (by linarith), by push_neg; exact ⟨hx0, by linarith⟩⟩]
      with y hy
    refine (hχ1 y).1 ⟨?_, ?_⟩
    · rcases hy.1 with h | h
      · exact Or.inl h
      · exact Or.inr h.le
    · have := hy.2
      push_neg at this ⊢
      exact ⟨this.1, this.2.le⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro y
    refine contDiffAt_const.add (ContDiffAt.add ?_ ?_)
    · by_cases hy : y ∈ U
      · exact hχs.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hy))
      · -- y is not in the closed support of χ
        have hcl : IsClosed {y : E | (y = 0 ∨ ρ y ≤ 1 + η) ∧ ¬ (y = 0 ∨ ρ y < 1 - η)} :=
          (hle _ (by linarith)).inter (hlt _ (by linarith)).isClosed_compl
        have hyn : y ∉ {y : E | (y = 0 ∨ ρ y ≤ 1 + η) ∧ ¬ (y = 0 ∨ ρ y < 1 - η)} := by
          rintro ⟨h1, h2⟩
          push_neg at h2
          obtain ⟨x, hx, he⟩ := hρS y h2.1
          have := (hgood x hx (ρ y) (abs_le.2 ⟨by linarith [h2.2],
            by linarith [h1.resolve_left h2.1]⟩)).1
          exact hy (he ▸ this)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hcl.isOpen_compl.mem_nhds hyn] with z hz
        have : z ∉ Function.support χ := by
          rw [hχsupp]
          rintro ⟨h1, h2⟩
          push_neg at h2
          exact hz ⟨Or.inr (h1.resolve_left h2.1).le, by push_neg; exact ⟨h2.1, h2.2.le⟩⟩
        rw [Function.notMem_support.1 this, zero_mul]
    · by_cases hy : y ∈ S
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hnear y hy] with z hz
        rw [hz, sub_self, zero_mul]
      · refine (contDiffAt_const.sub hχs.contDiffAt).mul ?_
        by_cases h : y = 0 ∨ ρ y < 1
        · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(hlt 1 one_pos).mem_nhds h] with z hz
          exact if_pos hz
        · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
          have h' : ¬ (y = 0 ∨ ρ y ≤ 1) := by
            push_neg at h ⊢
            refine ⟨h.1, lt_of_le_of_ne h.2 fun he => hy ((hS1 y).2 ⟨h.1, he.symm⟩)⟩
          filter_upwards [(hle 1 zero_le_one).isOpen_compl.mem_nhds h'] with z hz
          refine if_neg fun hcon => hz ?_
          rcases hcon with h | h
          · exact Or.inl h
          · exact Or.inr h.le
  · intro y
    constructor
    · intro hy
      by_contra hyS
      have h0' : χ y * F y + (1 - χ y) * G y = 0 := by
        have : (1 : ℝ) + (χ y * F y + (1 - χ y) * G y) = 1 := hy
        linarith
      have hχ0 : 0 ≤ χ y ∧ χ y ≤ 1 := hχr (mem_range_self y)
      by_cases hz : χ y = 0
      · rw [hz] at h0'
        simp only [zero_mul, sub_zero, one_mul, zero_add] at h0'
        simp only [G] at h0'
        split_ifs at h0' <;> norm_num at h0'
      · have hyN : y ∈ Function.support χ := hz
        rw [hχsupp] at hyN
        obtain ⟨h1, h2⟩ := hyN
        push_neg at h2
        have h1' := h1.resolve_left h2.1
        obtain ⟨x, hx, he⟩ := hρS y h2.1
        have hF1 : F x = 0 := hF0 x hx
        have hχp : 0 < χ y := lt_of_le_of_ne hχ0.1 (Ne.symm hz)
        rcases lt_trichotomy (ρ y) 1 with h | h | h
        · have hG : G y = -1 := if_pos (Or.inr h)
          have := hmono x hx ⟨by linarith [h2.2], by linarith⟩ (⟨by linarith, by linarith⟩ :
            (1 : ℝ) ∈ Icc (1 - η) (1 + η)) h
          simp only [one_smul, hF1, ← he] at this
          rw [hG] at h0'
          nlinarith [mul_neg_of_pos_of_neg hχp this]
        · exact hyS ((hS1 y).2 ⟨h2.1, h⟩)
        · have hG : G y = 1 := if_neg (by push_neg; exact ⟨h2.1, h.le⟩)
          have := hmono x hx (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ Icc (1 - η) (1 + η))
            ⟨by linarith [h2.2], by linarith⟩ h
          simp only [one_smul, hF1, ← he] at this
          rw [hG] at h0'
          nlinarith [mul_pos hχp this]
    · intro hy
      have h1 : χ y = 1 := (hnear y hy).self_of_nhds
      show (1 : ℝ) + (χ y * F y + (1 - χ y) * G y) = 1
      rw [h1, hF0 y hy]; ring
  · intro x hx
    filter_upwards [hnear x hx] with y hy
    show (1 : ℝ) + (χ y * F y + (1 - χ y) * G y) = F y + 1
    rw [hy]; ring

end StarShapedLevel

open StarShapedLevel

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 :=
  exists_contDiff_eventuallyEq_add_one_aux F U S hU hF hSU hS h0 hray hF0 htr

end

open Set Filter Topology
open scoped ContDiff

namespace StarShapedLevel

/-- A global defining function for a star-shaped hypersurface. Let `S` be a compact set in a
finite-dimensional real normed space, `0 ∉ S`, met exactly once by every ray from the origin. Let `F` be
smooth on an open set `U ⊇ S`, with `F = 0` and `dF(x) x > 0` on `S`. Then there is a smooth function `H`
on the whole space whose level `{H = 1}` is exactly `S` and which agrees with `F + 1` near every point
of `S`. -/
theorem exists_contDiff_eventuallyEq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 := by
  first
  | exact _root_.solution F U S hU hF hSU hS h0 hray hF0 htr
  | (apply _root_.solution <;> assumption)

end StarShapedLevel
