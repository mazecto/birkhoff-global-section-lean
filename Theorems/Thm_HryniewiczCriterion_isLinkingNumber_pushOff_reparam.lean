import Mathlib.Analysis.Calculus.ContDiff.Basic
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_of_isotopy
import Theorems.Thm_HryniewiczCriterion_linearIndependent_of_liouvilleForm_pos

section




namespace HryniewiczCriterion

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BHCC

private theorem Q2_smul (a : ℝ) (y : R4) : quatQ2 (a • y) = a • quatQ2 y := by
  ext i; fin_cases i <;> simp [quatQ2]

private theorem Q2_contDiff : ContDiff ℝ ∞ quatQ2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 2
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact (contDiff_apply ℝ ℝ 0).neg

private theorem dot_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) fun h => hy ?_
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (y i)).1 h.symm i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

private theorem nrm_pos {y : R4} (hy : y ≠ 0) : 0 < euclidNorm y := Real.sqrt_pos.2 (dot_pos hy)

private theorem nrm_smul {a : ℝ} (ha : 0 < a) (y : R4) : euclidNorm (a • y) = a * euclidNorm y := by
  have : dot4 (a • y) (a • y) = a ^ 2 * dot4 y y := by
    simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclidNorm, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, euclidNorm]

private theorem nrm_contDiff {γ : ℝ → R4} (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ s, γ s ≠ 0) :
    ContDiff ℝ ∞ (fun s => euclidNorm (γ s)) := by
  have hdot : ContDiff ℝ ∞ (fun x : R4 => dot4 x x) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
  exact (hdot.comp hγ).sqrt fun s => (dot_pos (h0 s)).ne'

private theorem radialNormalize_smul {a : ℝ} (ha : 0 < a) (y : R4) :
    radialNormalize (a • y) = radialNormalize y := by
  rw [radialNormalize, nrm_smul ha, smul_smul, radialNormalize]
  congr 1; field_simp

private theorem eq_smul_radialNormalize {y : R4} (hy : y ≠ 0) : y = euclidNorm y • radialNormalize y := by
  rw [radialNormalize, smul_smul, mul_inv_cancel₀ (nrm_pos hy).ne', one_smul]

private theorem ne_zero_of_liou {y v : R4} (h : 0 < liouvilleForm y v) : y ≠ 0 := by
  rintro rfl; simp [liouvilleForm] at h

private theorem liou_calc (y v : R4) (a b c : ℝ) :
    liouvilleForm (a • y) (b • y + c • v) = a * c * liouvilleForm y v := by
  simp [liouvilleForm]; ring

/-- `n` is the linking number of `γ` with its push-off along `E`. -/
private def SL (n : ℤ) (γ E : ℝ → R4) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    IsLinkingNumber (fun s => radialNormalize (γ s)) (fun s => radialNormalize (γ s + ε • E s)) n

private theorem SL_isotopy (n : ℤ) (Γ E : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hE : ContDiff ℝ ∞ (Function.uncurry E))
    (hΓper : ∀ τ s, Γ τ (s + 1) = Γ τ s) (hEper : ∀ τ s, E τ (s + 1) = E τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (deriv (Γ τ) s))
    (hEa : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, ∃ a b : ℝ, 0 < a ∧ E τ s = a • quatQ2 (Γ τ s) + b • Γ τ s)
    (h : SL n (Γ 0) (E 0)) : SL n (Γ 1) (E 1) := by
  obtain ⟨ε₁, h1, H⟩ := isLinkingNumber_pushOff_of_isotopy Γ E hΓ hE hΓper hEper hinj (by
    intro τ hτ s
    obtain ⟨a, b, ha, he⟩ := hEa τ hτ s
    rw [he]; exact linearIndependent_of_liouvilleForm_pos (hl τ hτ s) ha)
  obtain ⟨ε₂, h2, H2⟩ := h
  exact ⟨min ε₁ ε₂, lt_min h1 h2, fun ε h0 hε =>
    H ε h0 (hε.trans_le (min_le_left _ _)) _ (H2 ε h0 (hε.trans_le (min_le_right _ _)))⟩

/-- Changing the parametrization, the radial scale and the framing. -/
private theorem SL_reparam (m : ℤ) (γ : ℝ → R4) (hγ : ContDiff ℝ ∞ γ) (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (h κ a b : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hh1 : ∀ s, h (s + 1) = h s + 1)
    (hhd : ∀ s, 0 < deriv h s) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκp : ∀ s, κ (s + 1) = κ s) (hap : ∀ s, a (s + 1) = a s) (hbp : ∀ s, b (s + 1) = b s)
    (hκ0 : ∀ s, 0 < κ s) (ha0 : ∀ s, 0 < a s) (hSL : SL m γ (fun s => quatQ2 (γ s))) :
    SL m (fun s => κ s • γ (h s))
      (fun s => a s • quatQ2 (κ s • γ (h s)) + b s • (κ s • γ (h s))) := by
  let σ : ℝ → ℝ → ℝ := fun τ s => (1 - τ) * s + τ * h s
  let k : ℝ → ℝ → ℝ := fun τ s => (1 - τ) + τ * κ s
  let Γ : ℝ → ℝ → R4 := fun τ s => k τ s • γ (σ τ s)
  let E : ℝ → ℝ → R4 := fun τ s => ((1 - τ) + τ * a s) • quatQ2 (Γ τ s) + (τ * b s) • Γ τ s
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hsn : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hσs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => σ p.1 p.2) :=
    ((contDiff_const.sub hf).mul hsn).add (hf.mul (hh.comp hsn))
  have hks : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k p.1 p.2) :=
    (contDiff_const.sub hf).add (hf.mul (hκ.comp hsn))
  have hΓs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) := hks.smul (hγ.comp hσs)
  have hEs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E p.1 p.2) :=
    (((contDiff_const.sub hf).add (hf.mul (ha.comp hsn))).smul (Q2_contDiff.comp hΓs)).add
      ((hf.mul (hb.comp hsn)).smul hΓs)
  have hσ1 : ∀ τ s, σ τ (s + 1) = σ τ s + 1 := fun τ s => by simp only [σ, hh1]; ring
  have hΓp : ∀ τ s, Γ τ (s + 1) = Γ τ s := fun τ s => by
    simp only [Γ, k, hκp, hσ1, hper]
  have hσn : ∀ τ s (n : ℤ), σ τ (s + n) = σ τ s + n := by
    intro τ s n
    have hp : Function.Periodic (fun s => σ τ s - s) 1 := fun s => by
      show σ τ (s + 1) - (s + 1) = σ τ s - s
      rw [hσ1]; ring
    have := hp.int_mul n s
    simp only [mul_one] at this
    linarith
  have hhD : ∀ s, HasDerivAt h (deriv h s) s := fun s =>
    (hh.differentiable (by simp) s).hasDerivAt
  have hσd : ∀ τ s, HasDerivAt (σ τ) ((1 - τ) * 1 + τ * deriv h s) s := fun τ s =>
    ((hasDerivAt_id s).const_mul _).add ((hhD s).const_mul _)
  have hcomb : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, 0 < x → 0 < (1 - τ) + τ * x := by
    intro τ hτ x hx
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 hx
      linarith [hτ.2]
  have hσm : ∀ τ ∈ Icc (0 : ℝ) 1, StrictMono (σ τ) := by
    intro τ hτ
    refine strictMono_of_deriv_pos fun s => ?_
    rw [(hσd τ s).deriv, mul_one]; exact hcomb τ hτ _ (hhd s)
  have hmain := SL_isotopy m Γ E hΓs hEs hΓp (fun τ s => by simp only [E, hΓp, hap, hbp]) ?_ ?_ ?_ ?_
  · convert hmain using 2 with s s
    · simp only [Γ, k, σ]; simp
    · simp only [E, Γ, k, σ]; simp
  · intro τ hτ s t μ hμ he
    have h1 := hcomb τ hτ _ (hκ0 s)
    have h2 := hcomb τ hτ _ (hκ0 t)
    have he' : γ (σ τ s) = ((k τ s)⁻¹ * (μ * k τ t)) • γ (σ τ t) := by
      have he1 : k τ s • γ (σ τ s) = μ • (k τ t • γ (σ τ t)) := he
      rw [mul_smul, mul_smul, ← he1, smul_smul, inv_mul_cancel₀ (ne_of_gt h1), one_smul]
    obtain ⟨n, hn⟩ := hinj _ _ _ (mul_pos (inv_pos.2 h1) (mul_pos hμ h2)) he'
    exact ⟨n, (hσm τ hτ).injective (by rw [hn, hσn])⟩
  · intro τ hτ s
    have h1 := hcomb τ hτ _ (hκ0 s)
    have hκD : HasDerivAt (k τ) (τ * deriv κ s) s :=
      (((hκ.differentiable (by simp) s).hasDerivAt).const_mul τ).const_add _
    have hγD := ((hγ.differentiable (by simp) (σ τ s)).hasDerivAt).scomp s (hσd τ s)
    have hD : HasDerivAt (Γ τ) _ s := hκD.smul hγD
    have hl' := mul_pos (mul_pos h1 (mul_pos h1 (hcomb τ hτ _ (hhd s)))) (hl (σ τ s))
    have hDe : deriv (Γ τ) s = (τ * deriv κ s) • γ (σ τ s) +
        (k τ s * ((1 - τ) + τ * deriv h s)) • deriv γ (σ τ s) := by
      refine hD.deriv.trans ?_
      rw [add_comm, mul_smul (k τ s), mul_one]
      first | done | rfl
    rw [hDe]
    have := liou_calc (γ (σ τ s)) (deriv γ (σ τ s)) (k τ s) (τ * deriv κ s)
      (k τ s * ((1 - τ) + τ * deriv h s))
    rw [← this] at hl'
    exact hl'
  · intro τ hτ s
    exact ⟨_, _, hcomb τ hτ _ (ha0 s), rfl⟩
  · convert hSL using 2 with s s
    · simp only [Γ, k, σ]; simp
    · simp only [E, Γ, k, σ]; simp

end BHCC

open BHCC

private theorem isLinkingNumber_pushOff_reparam_aux (m : ℤ) (γ : ℝ → R4) (hγ : ContDiff ℝ ∞ γ)
    (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (h κ a b : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hh1 : ∀ s, h (s + 1) = h s + 1)
    (hhd : ∀ s, 0 < deriv h s) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκp : ∀ s, κ (s + 1) = κ s) (hap : ∀ s, a (s + 1) = a s) (hbp : ∀ s, b (s + 1) = b s)
    (hκ0 : ∀ s, 0 < κ s) (ha0 : ∀ s, 0 < a s)
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (κ s • γ (h s)))
        (fun s => radialNormalize (κ s • γ (h s) +
          ε • (a s • quatQ2 (κ s • γ (h s)) + b s • (κ s • γ (h s))))) m :=
  SL_reparam m γ hγ hper hinj hl h κ a b hh hh1 hhd hκ ha hb hκp hap hbp hκ0 ha0 hlink

end

end HryniewiczCriterion

open HryniewiczCriterion

open scoped ContDiff

private theorem solution (m : ℤ) (γ : ℝ → R4) (hγ : ContDiff ℝ ∞ γ)
    (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (h κ a b : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hh1 : ∀ s, h (s + 1) = h s + 1)
    (hhd : ∀ s, 0 < deriv h s) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκp : ∀ s, κ (s + 1) = κ s) (hap : ∀ s, a (s + 1) = a s) (hbp : ∀ s, b (s + 1) = b s)
    (hκ0 : ∀ s, 0 < κ s) (ha0 : ∀ s, 0 < a s)
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (κ s • γ (h s)))
        (fun s => radialNormalize (κ s • γ (h s) +
          ε • (a s • quatQ2 (κ s • γ (h s)) + b s • (κ s • γ (h s))))) m :=
  isLinkingNumber_pushOff_reparam_aux m γ hγ hper hinj hl h κ a b hh hh1 hhd hκ ha hb hκp hap hbp hκ0 ha0 hlink

end

namespace HryniewiczCriterion

open scoped ContDiff

/-- Let `γ` be a smooth `1`-periodic loop in `ℝ⁴ \ {0}`, embedded after radial projection and positively
transverse to `ker λ₀`. The linking number of `γ` with its small push-offs along `Q₂ γ` does not change if `γ`
is reparametrized by an orientation-preserving diffeomorphism `h` of the circle, rescaled by a positive
function `κ`, and pushed off along `a Q₂ + b` with `a > 0`. -/
theorem isLinkingNumber_pushOff_reparam (m : ℤ) (γ : ℝ → R4) (hγ : ContDiff ℝ ∞ γ)
    (hper : ∀ s, γ (s + 1) = γ s)
    (hinj : ∀ s t μ : ℝ, 0 < μ → γ s = μ • γ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s))
    (h κ a b : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hh1 : ∀ s, h (s + 1) = h s + 1)
    (hhd : ∀ s, 0 < deriv h s) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hκp : ∀ s, κ (s + 1) = κ s) (hap : ∀ s, a (s + 1) = a s) (hbp : ∀ s, b (s + 1) = b s)
    (hκ0 : ∀ s, 0 < κ s) (ha0 : ∀ s, 0 < a s)
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) m) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (κ s • γ (h s)))
        (fun s => radialNormalize (κ s • γ (h s) +
          ε • (a s • quatQ2 (κ s • γ (h s)) + b s • (κ s • γ (h s))))) m := by
  first
  | exact _root_.solution m γ hγ hper hinj hl h κ a b hh hh1 hhd hκ ha hb hκp hap hbp hκ0 ha0 hlink
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
