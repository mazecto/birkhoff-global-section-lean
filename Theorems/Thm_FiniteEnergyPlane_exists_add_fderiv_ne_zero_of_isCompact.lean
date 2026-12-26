import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_near_of_contDiff_one

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Convolution

/-- Removing the zeros of a `1`-form on a compact set by a `C⁰`-small exact change. -/
private theorem exists_add_fderiv_ne_zero_of_isCompact_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : E → E →L[ℝ] ℝ) (hβ : Continuous β) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (K N : Set E) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) (hFK : ∀ k ∈ K, F k = 0)
    (hdF : ∀ k ∈ K, fderiv ℝ F k ≠ 0) (hN0 : ∀ p ∈ N, p ∉ K → β p ≠ 0)
    (hno : ∀ k ∈ K, ∀ᶠ p in 𝓝 k, p ∉ K → ∀ c : ℝ, 0 ≤ c → β p + c • fderiv ℝ F p ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
      ∀ p ∈ N, β p + fderiv ℝ h p ≠ 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  set G : Set E := {p | fderiv ℝ F p ≠ 0 ∧ (p ∉ K → ∀ c : ℝ, 0 ≤ c → β p + c • fderiv ℝ F p ≠ 0)} with hG
  have hKG : K ⊆ interior G ∩ N := fun k hk => ⟨mem_interior_iff_mem_nhds.2
    ((hdc.continuousAt.eventually_ne (hdF k hk)).and (hno k hk)), hKN hk⟩
  obtain ⟨L, hLc, hKL, hLG⟩ := exists_compact_between hK (isOpen_interior.inter hN) hKG
  obtain ⟨L₁, hL₁c, hKL₁, hL₁L⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨θ', hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ E) hK.isClosed (show K ⊆ interior L₁ from hKL₁)
  set θ : E → ℝ := fun x => θ' x with hθ
  have hθs : ContDiff ℝ ∞ θ := θ'.contMDiff.contDiff
  have hθt : tsupport θ ⊆ L₁ := closure_minimal (fun x hx => by
    by_contra h; exact hx (hθ0 x h)) hL₁c.isClosed
  have hθc : HasCompactSupport θ := hL₁c.of_isClosed_subset (isClosed_tsupport _) hθt
  set O := interior {p | θ p = 1} with hO
  have hKO : K ⊆ O := fun k hk => mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hθ1 k hk)
  have hLG' : ∀ p ∈ L, p ∈ G := fun p hp => interior_subset (hLG hp).1
  have hL₁L' : L₁ ⊆ L := hL₁L.trans interior_subset
  obtain ⟨d₀, hd₀, hd⟩ := hLc.exists_forall_le' (a := (0 : ℝ)) hdc.norm.continuousOn
    fun p hp => norm_pos_iff.2 (hLG' p hp).1
  obtain ⟨B₀, hB₀⟩ := hLc.exists_bound_of_continuousOn hβ.continuousOn
  set B := max B₀ 0 with hB
  have hBn : 0 ≤ B := le_max_right _ _
  have hBb : ∀ p ∈ L, ‖β p‖ ≤ B := fun p hp => (hB₀ p hp).trans (le_max_left _ _)
  set C := (B + 1) / d₀ with hC
  have hC0 : 0 < C := by positivity
  have hCd : C * d₀ = B + 1 := div_mul_cancel₀ _ hd₀.ne'
  -- a uniform lower bound on the transition region
  have hA : IsCompact (L₁ ∩ Oᶜ) := hL₁c.inter_right isOpen_interior.isClosed_compl
  obtain ⟨m₁, hm₁, hm₁'⟩ := (hA.prod (isCompact_Icc (a := (0 : ℝ)) (b := C))).exists_forall_le'
    (f := fun q : E × ℝ => ‖β q.1 + q.2 • fderiv ℝ F q.1‖) (a := (0 : ℝ))
    (by fun_prop) fun q hq => norm_pos_iff.2
      ((hLG' _ (hL₁L' hq.1.1)).2 (fun h => hq.1.2 (hKO h)) _ hq.2.1)
  set m := min m₁ 1 with hm
  have hm0 : 0 < m := lt_min hm₁ one_pos
  have hmA : ∀ p ∈ L₁ ∩ Oᶜ, ∀ c : ℝ, 0 ≤ c → m ≤ ‖β p + c • fderiv ℝ F p‖ := by
    intro p hp c hc
    by_cases hcC : c ≤ C
    · exact (min_le_left _ _).trans (hm₁' (p, c) ⟨hp, hc, hcC⟩)
    · refine (min_le_right _ _).trans ?_
      have h1 := hd p (hL₁L' hp.1)
      have h2 := hBb p (hL₁L' hp.1)
      have h3 : ‖c • fderiv ℝ F p‖ = c * ‖fderiv ℝ F p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      have h4 : ‖c • fderiv ℝ F p‖ ≤ ‖β p + c • fderiv ℝ F p‖ + ‖β p‖ := by
        have := norm_sub_le (β p + c • fderiv ℝ F p) (β p)
        rwa [add_sub_cancel_left] at this
      have h5 : B + 1 ≤ c * ‖fderiv ℝ F p‖ := by
        rw [← hCd]; exact mul_le_mul (not_le.1 hcC).le h1 hd₀.le hc
      linarith
  obtain ⟨T₀, hT₀⟩ := (hθc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hθs.continuous_fderiv (by simp))
  have hTn : 0 ≤ T₀ := (norm_nonneg _).trans (hT₀ 0)
  set η := min (δ / 8) (m / (2 * (T₀ + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 2 * η * T₀ < m := by
    have h1 : η * (2 * (T₀ + 1)) ≤ m := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  have hη2 : 2 * η ≤ δ / 4 := by linarith [min_le_left (δ / 8) (m / (2 * (T₀ + 1)))]
  set κ : ℝ → ℝ := fun x => η * Real.arctan (C / η * x) with hκ
  have hκd : ∀ x, HasDerivAt κ (C / (1 + (C / η * x) ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => C / η * x) (C / η) x := by
      simpa using (hasDerivAt_id x).const_mul (C / η)
    have h2 := (h1.arctan).const_mul η
    have h3 : C / (1 + (C / η * x) ^ 2) = η * (1 / (1 + (C / η * x) ^ 2) * (C / η)) := by
      rw [mul_comm η, mul_assoc, div_mul_cancel₀ C hη0.ne', one_div, inv_mul_eq_div]
    rw [h3]; exact h2
  have hκb : ∀ x, |κ x| ≤ 2 * η := by
    intro x
    rw [hκ]; simp only
    rw [abs_mul, abs_of_pos hη0]
    have h1 := Real.arctan_lt_pi_div_two (C / η * x)
    have h2 := Real.neg_pi_div_two_lt_arctan (C / η * x)
    have h3 := Real.pi_lt_four
    have : |Real.arctan (C / η * x)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hκs : ContDiff ℝ 1 κ := contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  set h₁ : E → ℝ := fun p => θ p * κ (F p) with hh₁
  have hh₁s : ContDiff ℝ 1 h₁ := (hθs.of_le (by simp)).mul (hκs.comp hF)
  have hh₁t : tsupport h₁ ⊆ tsupport θ := closure_mono fun x hx => by
    intro h; exact hx (by simp [hh₁, h])
  have hh₁c : HasCompactSupport h₁ := hθc.of_isClosed_subset (isClosed_tsupport _) hh₁t
  have hh₁d : ∀ p, fderiv ℝ h₁ p =
      (θ p * (C / (1 + (C / η * F p) ^ 2))) • fderiv ℝ F p + κ (F p) • fderiv ℝ θ p := by
    intro p
    have a1 := (hθs.differentiable (by simp) p).hasFDerivAt
    have a2 := (hκd (F p)).comp_hasFDerivAt p (hF.differentiable one_ne_zero p).hasFDerivAt
    have a3 : HasFDerivAt h₁ (θ p • ((C / (1 + (C / η * F p) ^ 2)) • fderiv ℝ F p) +
        κ (F p) • fderiv ℝ θ p) p := a1.mul a2
    rw [a3.fderiv, smul_smul]
  have hmain : ∀ p ∈ L, β p + fderiv ℝ h₁ p ≠ 0 := by
    intro p hp
    rw [hh₁d]
    have hκ' : 0 ≤ C / (1 + (C / η * F p) ^ 2) := by positivity
    by_cases hpO : p ∈ O
    · have e1 : θ p = 1 := interior_subset (s := {p | θ p = 1}) hpO
      have e2 : fderiv ℝ θ p = 0 := by
        have : θ =ᶠ[𝓝 p] fun _ => 1 := mem_interior_iff_mem_nhds.1 hpO
        rw [this.fderiv_eq]; simp
      rw [e1, e2, smul_zero, add_zero, one_mul]
      by_cases hpK : p ∈ K
      · rw [hFK p hpK]
        intro h0
        have h1 : β p = -((C / (1 + (C / η * 0) ^ 2)) • fderiv ℝ F p) := eq_neg_of_add_eq_zero_left h0
        have h2 := hBb p hp
        have h3 := hd p hp
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs] at h2
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at h2
        rw [abs_of_pos hC0] at h2
        have := mul_le_mul_of_nonneg_left h3 hC0.le
        linarith
      · exact (hLG' p hp).2 hpK _ hκ'
    · by_cases hpL : p ∈ L₁
      · intro h0
        have h1 := hmA p ⟨hpL, hpO⟩ _ (mul_nonneg (hθI p).1 hκ')
        rw [← add_assoc] at h0
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_eq_abs] at h1
        have h2 := mul_le_mul (hκb (F p)) (hT₀ p) (norm_nonneg _) (by positivity)
        linarith
      · have hpt : p ∉ tsupport θ := fun h => hpL (hθt h)
        have e1 : θ p = 0 := image_eq_zero_of_notMem_tsupport hpt
        have e2 : fderiv ℝ θ p = 0 := by
          by_contra h
          exact hpt (support_fderiv_subset ℝ h)
        rw [e1, e2]
        simpa using hN0 p (hLG hp).2 fun h => hpL (interior_subset (hKL₁ h))
  obtain ⟨m₂, hm₂, hm₂'⟩ := hLc.exists_forall_le' (a := (0 : ℝ))
    (f := fun p => ‖β p + fderiv ℝ h₁ p‖)
    (hβ.add (hh₁s.continuous_fderiv one_ne_zero)).norm.continuousOn
    fun p hp => norm_pos_iff.2 (hmain p hp)
  obtain ⟨h, hhs, hhc, hht, hhe⟩ := exists_contDiff_near_of_contDiff_one h₁ hh₁s hh₁c (interior L)
    isOpen_interior ((hh₁t.trans hθt).trans hL₁L) (min (δ / 4) (m₂ / 2)) (by positivity)
  refine ⟨h, hhs, hhc, hht.trans fun p hp => (hLG (interior_subset hp)).2, fun p => ?_, fun p hp => ?_⟩
  · have h1 := (hhe p).1.trans (min_le_left _ _)
    have h2 : |h₁ p| ≤ δ / 4 := by
      rw [hh₁]; simp only
      rw [abs_mul, abs_of_nonneg (hθI p).1]
      have := hκb (F p)
      nlinarith [(hθI p).1, (hθI p).2, abs_nonneg (κ (F p))]
    have h3 : |h p| ≤ |h p - h₁ p| + |h₁ p| := by
      have := abs_add_le (h p - h₁ p) (h₁ p); rwa [sub_add_cancel] at this
    linarith
  · by_cases hpL : p ∈ L
    · intro h0
      have h1 := hm₂' p hpL
      have h2 := (hhe p).2.trans (min_le_right _ _)
      have h3 : β p + fderiv ℝ h₁ p = -(fderiv ℝ h p - fderiv ℝ h₁ p) := by
        rw [eq_neg_of_add_eq_zero_left h0]; abel
      rw [h3, norm_neg] at h1
      linarith
    · have : fderiv ℝ h p = 0 := by
        by_contra hne
        exact hpL (interior_subset (hht (support_fderiv_subset ℝ hne)))
      rw [this, add_zero]
      exact hN0 p hp fun hk => hpL (interior_subset (hKL hk))

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : E → E →L[ℝ] ℝ) (hβ : Continuous β) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (K N : Set E) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) (hFK : ∀ k ∈ K, F k = 0)
    (hdF : ∀ k ∈ K, fderiv ℝ F k ≠ 0) (hN0 : ∀ p ∈ N, p ∉ K → β p ≠ 0)
    (hno : ∀ k ∈ K, ∀ᶠ p in 𝓝 k, p ∉ K → ∀ c : ℝ, 0 ≤ c → β p + c • fderiv ℝ F p ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
      ∀ p ∈ N, β p + fderiv ℝ h p ≠ 0 :=
  exists_add_fderiv_ne_zero_of_isCompact_aux β hβ F hF K N hK hN hKN hFK hdF hN0 hno δ hδ

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Removing the zeros of a one-form by a small exact form. Let `β` be a continuous one-form on a finite-dimensional real normed
space, `K` compact, `N ⊇ K` open, and suppose `β` has no zeros in `N \ K`. Let `F` be a `C¹` function with `F = 0` and `dF ≠ 0` on `K`, such
that near each point of `K` and off `K` the form `β + c dF` is nonzero for every `c ≥ 0`. Then for every `δ > 0` there is a smooth function
`h` with compact support in `N` and `|h| < δ` such that `β + dh` has no zeros in `N`. -/
theorem exists_add_fderiv_ne_zero_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : E → E →L[ℝ] ℝ) (hβ : Continuous β) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (K N : Set E) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) (hFK : ∀ k ∈ K, F k = 0)
    (hdF : ∀ k ∈ K, fderiv ℝ F k ≠ 0) (hN0 : ∀ p ∈ N, p ∉ K → β p ≠ 0)
    (hno : ∀ k ∈ K, ∀ᶠ p in 𝓝 k, p ∉ K → ∀ c : ℝ, 0 ≤ c → β p + c • fderiv ℝ F p ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
      ∀ p ∈ N, β p + fderiv ℝ h p ≠ 0 := by
  first
  | exact _root_.solution β hβ F hF K N hK hN hKN hFK hdF hN0 hno δ hδ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
