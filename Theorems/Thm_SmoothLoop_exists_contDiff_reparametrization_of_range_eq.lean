import Mathlib
import Theorems.Thm_exists_contDiffAt_leftInverse_of_injective_fderiv
import Theorems.Thm_HryniewiczCriterion_exists_continuous_lift_of_continuous_mod_one

section


open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

private theorem exists_contDiff_reparametrization_of_range_eq_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (α β : ℝ → E) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hαp : ∀ s, α (s + 1) = α s) (hβp : ∀ s, β (s + 1) = β s)
    (hαi : ∀ s t, α s = α t → ∃ n : ℤ, s = t + n) (hβi : ∀ s t, β s = β t → ∃ n : ℤ, s = t + n)
    (hα' : ∀ s, deriv α s ≠ 0) (hβ' : ∀ s, deriv β s ≠ 0) (hr : range β = range α) :
    ∃ (h : ℝ → ℝ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s + ε) ∧
      (∀ s, deriv h s ≠ 0) ∧ ∀ s, β s = α (h s) := by
  have hαper : Function.Periodic α 1 := hαp
  choose f hf using fun s => hr.subset (mem_range_self s)
  -- the continuous lift
  let A : AddCircle (1 : ℝ) → E := hαper.lift
  have hAc : Continuous A := continuous_coinduced_dom.2 hα.continuous
  have hAi : Function.Injective A := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | H s => ?_
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    obtain ⟨n, hn⟩ := hαi s t h
    have : ((t + n : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
      have := AddCircle.coe_add_period (1 : ℝ) t
      rw [AddCircle.coe_add]
      have h0 : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
      rw [h0, add_zero]
    rw [hn]; exact this
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hemb : IsEmbedding A := (hAc.isClosedEmbedding hAi).isEmbedding
  have hfc : Continuous fun s => (f s : AddCircle (1 : ℝ)) := by
    rw [hemb.continuous_iff]
    convert hβ.continuous using 1
    ext s; exact hf s
  obtain ⟨h, hhc, hhf⟩ := HryniewiczCriterion.exists_continuous_lift_of_continuous_mod_one f hfc
  have hαn : ∀ (n : ℤ) s, α (s + n) = α s := fun n s => by
    have := hαper.int_mul n s
    simpa using this
  have hβh : ∀ s, β s = α (h s) := by
    intro s
    obtain ⟨n, hn⟩ := hhf s
    rw [hn, hαn, hf]
  have hαd : ∀ s, HasDerivAt α (deriv α s) s := fun s =>
    (hα.differentiable (by simp) s).hasDerivAt
  have hαinj : ∀ s, Function.Injective (fderiv ℝ α s) := by
    intro s
    rw [injective_iff_map_eq_zero]
    intro v hv
    have : fderiv ℝ α s v = v • deriv α s := by
      rw [(hαd s).hasFDerivAt.fderiv]; simp
    rw [this] at hv
    exact (smul_eq_zero.1 hv).resolve_right (hα' s)
  have hhs : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro s
    obtain ⟨g, hg, hgα⟩ := exists_contDiffAt_leftInverse_of_injective_fderiv
      (hα.contDiffAt (x := h s)) (hαinj (h s))
    rw [← hβh] at hg
    refine (hg.comp s hβ.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hhc.continuousAt.eventually hgα] with t ht
    simp only [Function.comp, hβh t, ht]
  have hhd : ∀ s, HasDerivAt h (deriv h s) s := fun s =>
    (hhs.differentiable (by simp) s).hasDerivAt
  have hd0 : ∀ s, deriv h s ≠ 0 := by
    intro s h0
    have h1 := (hαd (h s)).scomp s (hhd s)
    rw [h0, zero_smul] at h1
    apply hβ' s
    have : β = α ∘ h := funext hβh
    rw [this]; exact h1.deriv
  -- the degree
  have hint : ∀ s, ∃ n : ℤ, h (s + 1) - h s = n := by
    intro s
    obtain ⟨n, hn⟩ := hαi (h (s + 1)) (h s) (by rw [← hβh, ← hβh, hβp])
    exact ⟨n, by rw [hn]; ring⟩
  choose n hn using hint
  have hnc : Continuous fun s => ((n s : ℤ) : ℝ) := by
    simp only [← hn]
    exact (hhc.comp (continuous_id.add continuous_const)).sub hhc
  have hnc' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hnc
  have hconst : ∀ s, n s = n 0 := fun s =>
    PreconnectedSpace.constant inferInstance hnc'
  have hper : ∀ s, h (s + 1) = h s + n 0 := by
    intro s; rw [← hconst s, ← hn s]; ring
  have hinj : ∀ s, 0 < s → s < 1 → ∀ m : ℤ, h s ≠ h 0 + m := by
    intro s h0 h1 m hm
    obtain ⟨k, hk⟩ := hβi s 0 (by rw [hβh, hβh, hm, hαn])
    rw [zero_add] at hk
    rw [hk] at h0 h1
    have h0' : (0 : ℤ) < k := by exact_mod_cast h0
    have h1' : k < 1 := by exact_mod_cast h1
    omega
  have h01 : h 1 = h 0 + n 0 := by simpa using hper 0
  refine ⟨h, n 0, ?_, hhs, hper, hd0, hβh⟩
  by_contra hcon
  push_neg at hcon
  rcases lt_trichotomy (n 0) 0 with hlt | h0 | hgt
  · have h2 : n 0 ≤ -2 := by omega
    have h2' : ((n 0 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h2
    have : h 0 + ((-1 : ℤ) : ℝ) ∈ Ioo (h 1) (h 0) := by
      rw [h01]; push_cast; constructor <;> linarith
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo' zero_le_one hhc.continuousOn this
    exact hinj s hs.1 hs.2 _ he
  · obtain ⟨s, -, hs⟩ := exists_deriv_eq_zero (f := h) zero_lt_one hhc.continuousOn (by
      rw [h01, h0]; simp)
    exact hd0 s hs
  · have h2 : 2 ≤ n 0 := by omega
    have h2' : (2 : ℝ) ≤ ((n 0 : ℤ) : ℝ) := by exact_mod_cast h2
    have : h 0 + ((1 : ℤ) : ℝ) ∈ Ioo (h 0) (h 1) := by
      rw [h01]; push_cast; constructor <;> linarith
    obtain ⟨s, hs, he⟩ := intermediate_value_Ioo zero_le_one hhc.continuousOn this
    exact hinj s hs.1 hs.2 _ he

end SmoothLoop

open SmoothLoop

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (α β : ℝ → E) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hαp : ∀ s, α (s + 1) = α s) (hβp : ∀ s, β (s + 1) = β s)
    (hαi : ∀ s t, α s = α t → ∃ n : ℤ, s = t + n) (hβi : ∀ s t, β s = β t → ∃ n : ℤ, s = t + n)
    (hα' : ∀ s, deriv α s ≠ 0) (hβ' : ∀ s, deriv β s ≠ 0) (hr : range β = range α) :
    ∃ (h : ℝ → ℝ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s + ε) ∧
      (∀ s, deriv h s ≠ 0) ∧ ∀ s, β s = α (h s) :=
  exists_contDiff_reparametrization_of_range_eq_aux α β hα hβ hαp hβp hαi hβi hα' hβ' hr

end

open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

/-- Two smooth regular `1`-periodic parametrizations of the same embedded closed curve in a
finite-dimensional real normed space differ by a diffeomorphism of the circle: `β = α ∘ h` with `h`
smooth, `h' ≠ 0` and `h (s + 1) = h s ± 1`. -/
theorem exists_contDiff_reparametrization_of_range_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (α β : ℝ → E) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hαp : ∀ s, α (s + 1) = α s) (hβp : ∀ s, β (s + 1) = β s)
    (hαi : ∀ s t, α s = α t → ∃ n : ℤ, s = t + n) (hβi : ∀ s t, β s = β t → ∃ n : ℤ, s = t + n)
    (hα' : ∀ s, deriv α s ≠ 0) (hβ' : ∀ s, deriv β s ≠ 0) (hr : range β = range α) :
    ∃ (h : ℝ → ℝ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s + ε) ∧
      (∀ s, deriv h s ≠ 0) ∧ ∀ s, β s = α (h s) := by
  first
  | exact _root_.solution α β hα hβ hαp hβp hαi hβi hα' hβ' hr
  | (apply _root_.solution <;> assumption)

end SmoothLoop
