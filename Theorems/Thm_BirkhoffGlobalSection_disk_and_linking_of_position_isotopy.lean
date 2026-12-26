import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_unique_scale
import Theorems.Thm_HryniewiczCriterion_exists_spanning_disk_of_isotopy
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_of_half_plane_isotopy

section




namespace BirkhoffGlobalSection

open Set
open scoped ContDiff

namespace T116P

private theorem fderiv_eq (K : Phase → ℝ) (s v : Phase) :
    fderiv ℝ K s v = -v 0 * hamiltonianVectorField K s 2 - v 1 * hamiltonianVectorField K s 3 +
      v 2 * hamiltonianVectorField K s 0 + v 3 * hamiltonianVectorField K s 1 := by
  have h : v = v 0 • coordinateVector 0 + v 1 • coordinateVector 1 + v 2 • coordinateVector 2
      + v 3 • coordinateVector 3 := by
    ext i; fin_cases i <;> simp [coordinateVector]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]
  simp only [hamiltonianVectorField, partialDerivative, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem hvf_smooth (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun x => hamiltonianVectorField (leviCivitaHamiltonian μ c) x i) s := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (leviCivitaHamiltonian μ c)) s :=
    (leviCivita_smoothAt_of_secondCollisionFree μ c s hD).fderiv_right (by simp)
  have h2 : ∀ j, ContDiffAt ℝ ∞ (fun x => partialDerivative (leviCivitaHamiltonian μ c) x j) s :=
    fun j => h1.clm_apply contDiffAt_const
  fin_cases i
  · exact h2 2
  · exact h2 3
  · exact (h2 0).neg
  · exact (h2 1).neg

end T116P

open T116P HryniewiczCriterion in
private theorem disk_and_linking_of_position_isotopy_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (m : ℤ) (Γ : ℝ → ℝ → Phase)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hmem : ∀ τ s, Γ τ s ∈ leftEnergyComponent μ c)
    (hinj : ∀ τ s t, Γ τ s 0 = Γ τ t 0 → Γ τ s 1 = Γ τ t 1 → ∃ n : ℤ, s = t + n)
    (hv : ∀ τ s, ¬ (BirkhoffGlobalSection.hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 = 0 ∧
      BirkhoffGlobalSection.hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1 = 0))
    (hd : ∀ τ s, ∃ a : ℝ, 0 < a ∧
      deriv (Γ τ) s 0 = a * BirkhoffGlobalSection.hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 ∧
      deriv (Γ τ) s 1 = a * BirkhoffGlobalSection.hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1)
    (γ : ℝ → ℝ → R4)
    (hγ : ∀ τ s, γ τ s = ![Γ τ s 2, Γ τ s 0, Γ τ s 3, Γ τ s 1])
    (hl0 : ∀ s, 0 < liouvilleForm (γ 0 s) (deriv (γ 0) s))
    (hl1 : ∀ s, 0 < liouvilleForm (γ 1 s) (deriv (γ 1) s))
    (hdisk : ∃ e : HryniewiczCriterion.Plane → R4, IsSmoothDiskEmbedding e ∧
      (∀ u, euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
        (fun s => HryniewiczCriterion.radialNormalize (γ 0 s + ε • quatQ2 (γ 0 s))) m) :
    (∃ e : HryniewiczCriterion.Plane → R4, IsSmoothDiskEmbedding e ∧
      (∀ u, euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (γ 1 s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 1 s))
        (fun s => HryniewiczCriterion.radialNormalize (γ 1 s + ε • quatQ2 (γ 1 s))) m := by
  set K := leviCivitaHamiltonian μ c with hK
  let h : ℝ → ℝ → Phase := fun τ s => BirkhoffGlobalSection.hamiltonianVectorField K (Γ τ s)
  have hloc : ∀ τ s, K (Γ τ s) = 0 ∧ 0 < secondCollisionDistanceSq (Γ τ s) := fun τ s =>
    show Γ τ s ∈ regularEnergyLocus μ c from connectedComponentIn_subset _ _ (hmem τ s)
  have hr : ∀ τ s, 0 < fderiv ℝ K (Γ τ s) (Γ τ s) := fun τ s =>
    left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc _ (hmem τ s)
  -- smoothness
  have gΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2 i := fun i => (contDiff_apply ℝ ℝ i).comp hΓ
  have gh : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2 i := fun i =>
    contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp p (g := fun x => BirkhoffGlobalSection.hamiltonianVectorField K x i)
        (f := Function.uncurry Γ) (hvf_smooth μ c _ (hloc p.1 p.2).2 i) hΓ.contDiffAt
  have hΓd : ∀ τ s, HasDerivAt (Γ τ) (deriv (Γ τ) s) s := fun τ s =>
    ((hΓ.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (τ, s))).differentiable
      (by simp) s).hasDerivAt
  have hγs : ContDiff ℝ ∞ (Function.uncurry γ) := by
    have : Function.uncurry γ = fun p => ![Γ p.1 p.2 2, Γ p.1 p.2 0, Γ p.1 p.2 3, Γ p.1 p.2 1] :=
      funext fun p => hγ p.1 p.2
    rw [this]; refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact gΓ 2
    · exact gΓ 0
    · exact gΓ 3
    · exact gΓ 1
  have hγd : ∀ τ s, deriv (γ τ) s =
      ![deriv (Γ τ) s 2, deriv (Γ τ) s 0, deriv (Γ τ) s 3, deriv (Γ τ) s 1] := by
    intro τ s
    refine HasDerivAt.deriv ?_
    rw [show γ τ = _ from funext (hγ τ), hasDerivAt_pi]
    have := hasDerivAt_pi.1 (hΓd τ s)
    intro i; fin_cases i
    · exact this 2
    · exact this 0
    · exact this 3
    · exact this 1
  have hγp : ∀ τ s, γ τ (s + 1) = γ τ s := fun τ s => by rw [hγ, hγ, hper]
  -- the energy is constant along the loops
  have hE : ∀ τ s, fderiv ℝ K (Γ τ s) (deriv (Γ τ) s) = 0 := by
    intro τ s
    have h1 := ((leviCivita_smoothAt_of_secondCollisionFree μ c _ (hloc τ s).2).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hΓd τ s)
    have h2 : (leviCivitaHamiltonian μ c) ∘ Γ τ = fun _ => 0 := funext fun s => (hloc τ s).1
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const s 0)
  have hN : ∀ τ s, 0 < h τ s 0 ^ 2 + h τ s 1 ^ 2 := by
    intro τ s
    by_contra hcon
    push Not at hcon
    exact hv τ s ⟨by nlinarith [sq_nonneg (h τ s 0), sq_nonneg (h τ s 1)],
      by nlinarith [sq_nonneg (h τ s 0), sq_nonneg (h τ s 1)]⟩
  have hrE : ∀ τ s, fderiv ℝ K (Γ τ s) (Γ τ s) = -Γ τ s 0 * h τ s 2 - Γ τ s 1 * h τ s 3 +
      Γ τ s 2 * h τ s 0 + Γ τ s 3 * h τ s 1 := fun τ s => fderiv_eq K _ _
  have hr' : ∀ τ s, 0 < -Γ τ s 0 * h τ s 2 - Γ τ s 1 * h τ s 3 +
      Γ τ s 2 * h τ s 0 + Γ τ s 3 * h τ s 1 := fun τ s => by rw [← hrE]; exact hr τ s
  -- embedded after radial projection
  have hinj' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t k : ℝ, 0 < k → γ τ s = k • γ τ t → ∃ n : ℤ, s = t + n := by
    intro τ _ s t k hk he
    have he' : Γ τ s = k • Γ τ t := by
      rw [hγ, hγ] at he
      ext i; fin_cases i
      · exact congrFun he 1
      · exact congrFun he 3
      · exact congrFun he 0
      · exact congrFun he 2
    have h0 : Γ τ t ≠ 0 := fun h => by have := hr τ t; rw [h] at this; simp at this
    set N := Real.sqrt (zNormSq (Γ τ t) + wNormSq (Γ τ t)) with hNd
    have hNp : 0 < zNormSq (Γ τ t) + wNormSq (Γ τ t) := by
      by_contra hcon
      push Not at hcon
      simp only [zNormSq, wNormSq] at hcon
      have a0 := sq_nonneg (Γ τ t 0)
      have a1 := sq_nonneg (Γ τ t 1)
      have a2 := sq_nonneg (Γ τ t 2)
      have a3 := sq_nonneg (Γ τ t 3)
      have b0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a0)
      have b1 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a1)
      have b2 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a2)
      have b3 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) a3)
      apply h0; ext i
      fin_cases i
      · exact b0
      · exact b1
      · exact b2
      · exact b3
    have hN0 : 0 < N := Real.sqrt_pos.2 hNp
    have hN2 : N ^ 2 = zNormSq (Γ τ t) + wNormSq (Γ τ t) := Real.sq_sqrt hNp.le
    have hk1 := left_component_ray_unique_scale μ c hμ0 hμ1 hc (N⁻¹ • Γ τ t) (by
      show (N⁻¹ * Γ τ t 0) ^ 2 + (N⁻¹ * Γ τ t 1) ^ 2 + ((N⁻¹ * Γ τ t 2) ^ 2 + (N⁻¹ * Γ τ t 3) ^ 2) = 1
      simp only [zNormSq, wNormSq] at hN2
      field_simp; linarith) (k * N) N (mul_pos hk hN0) hN0
      (by
        have : (fun i => k * N * (N⁻¹ • Γ τ t) i) = Γ τ s := by
          rw [he']; ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
        rw [this]; exact hmem τ s)
      (by
        have : (fun i => N * (N⁻¹ • Γ τ t) i) = Γ τ t := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
        rw [this]; exact hmem τ t)
    have hk2 : k = 1 := by
      have : (k - 1) * N = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right hN0.ne']
    rw [hk2, one_smul] at he'
    exact hinj τ s t (congrFun he' 0) (congrFun he' 1)
  -- the velocity in the frame
  let X : ℝ → ℝ → R4 := fun τ s => ![h τ s 2, h τ s 0, h τ s 3, h τ s 1]
  let E : ℝ → ℝ → R4 := fun τ s => ![-h τ s 1, 0, h τ s 0, 0]
  have hdec : ∀ τ s, ∃ a b : ℝ, 0 < a ∧ deriv (γ τ) s = a • X τ s + b • E τ s := by
    intro τ s
    obtain ⟨a, ha, h0, h1⟩ := hd τ s
    have h0' : deriv (Γ τ) s 0 = a * h τ s 0 := h0
    have h1' : deriv (Γ τ) s 1 = a * h τ s 1 := h1
    have hE' : -deriv (Γ τ) s 0 * h τ s 2 - deriv (Γ τ) s 1 * h τ s 3 +
      deriv (Γ τ) s 2 * h τ s 0 + deriv (Γ τ) s 3 * h τ s 1 = 0 := by
      rw [← hE τ s]; exact (fderiv_eq K _ _).symm
    rw [h0', h1'] at hE'
    have hn := (hN τ s).ne'
    set u2 := deriv (Γ τ) s 2 - a * h τ s 2 with hu2
    set u3 := deriv (Γ τ) s 3 - a * h τ s 3 with hu3
    have hort : u2 * h τ s 0 + u3 * h τ s 1 = 0 := by rw [hu2, hu3]; linarith
    refine ⟨a, (-(h τ s 1) * u2 + h τ s 0 * u3) / (h τ s 0 ^ 2 + h τ s 1 ^ 2), ha, ?_⟩
    rw [hγd]
    have e2 : u2 = (-(h τ s 1) * u2 + h τ s 0 * u3) / (h τ s 0 ^ 2 + h τ s 1 ^ 2) * -h τ s 1 := by
      field_simp; linear_combination h τ s 0 * hort
    have e3 : u3 = (-(h τ s 1) * u2 + h τ s 0 * u3) / (h τ s 0 ^ 2 + h τ s 1 ^ 2) * h τ s 0 := by
      field_simp; linear_combination h τ s 1 * hort
    ext i; fin_cases i
    · show deriv (Γ τ) s 2 = a * h τ s 2 + _ * -h τ s 1
      rw [← e2, hu2]; ring
    · show deriv (Γ τ) s 0 = a * h τ s 0 + _ * 0
      rw [h0']; ring
    · show deriv (Γ τ) s 3 = a * h τ s 3 + _ * h τ s 0
      rw [← e3, hu3]; ring
    · show deriv (Γ τ) s 1 = a * h τ s 1 + _ * 0
      rw [h1']; ring
  constructor
  · obtain ⟨e, h1, h2, h3⟩ := hdisk
    refine exists_spanning_disk_of_isotopy γ hγs hγp hinj' (fun τ _ s => ?_) e h1 h2 h3
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' : a • Γ τ s + b • deriv (Γ τ) s = 0 := by
      rw [hγ, hγd] at hab
      ext i; fin_cases i
      · exact congrFun hab 1
      · exact congrFun hab 3
      · exact congrFun hab 0
      · exact congrFun hab 2
    have h4 := congrArg (fderiv ℝ K (Γ τ s)) hab'
    rw [map_add, map_smul, map_smul, hE, smul_zero, add_zero, map_zero, smul_eq_mul] at h4
    have ha := (mul_eq_zero.1 h4).resolve_right (hr τ s).ne'
    refine ⟨ha, ?_⟩
    rw [ha, zero_smul, zero_add] at hab'
    obtain ⟨a', ha', h5, h6⟩ := hd τ s
    by_contra hb
    have h7 := (smul_eq_zero.1 hab').resolve_left hb
    rw [h7] at h5 h6
    exact hv τ s ⟨((mul_eq_zero.1 h5.symm).resolve_left ha'.ne'),
      ((mul_eq_zero.1 h6.symm).resolve_left ha'.ne')⟩
  · let N : ℝ → ℝ → ℝ := fun τ s => h τ s 0 ^ 2 + h τ s 1 ^ 2
    let R : ℝ → ℝ → ℝ := fun τ s => -Γ τ s 0 * h τ s 2 - Γ τ s 1 * h τ s 3 +
      Γ τ s 2 * h τ s 0 + Γ τ s 3 * h τ s 1
    let κ : ℝ → ℝ → ℝ := fun τ s => (h τ s 0 * Γ τ s 0 + h τ s 1 * Γ τ s 1) / R τ s
    let η : ℝ → ℝ → R4 := fun τ s => ![(N τ s)⁻¹ * -(κ τ s * h τ s 0),
      (N τ s)⁻¹ * (h τ s 0 + κ τ s * h τ s 2), (N τ s)⁻¹ * -(κ τ s * h τ s 1),
      (N τ s)⁻¹ * (h τ s 1 + κ τ s * h τ s 3)]
    have hR0 : ∀ τ s, R τ s ≠ 0 := fun τ s => (hr' τ s).ne'
    have hN0 : ∀ τ s, N τ s ≠ 0 := fun τ s => (hN τ s).ne'
    have gN : ContDiff ℝ ∞ fun p : ℝ × ℝ => (N p.1 p.2)⁻¹ :=
      (((gh 0).pow 2).add ((gh 1).pow 2)).inv fun p => hN0 _ _
    have gR : ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 p.2 :=
      ((((gΓ 0).neg.mul (gh 2)).sub ((gΓ 1).mul (gh 3))).add ((gΓ 2).mul (gh 0))).add
        ((gΓ 3).mul (gh 1))
    have gκ : ContDiff ℝ ∞ fun p : ℝ × ℝ => κ p.1 p.2 :=
      (((gh 0).mul (gΓ 0)).add ((gh 1).mul (gΓ 1))).div gR fun p => hR0 _ _
    have hhp : ∀ τ s, h τ (s + 1) = h τ s := fun τ s => by simp only [h, hper]
    refine isLinkingNumber_pushOff_of_half_plane_isotopy m γ X E η hγs ?_ ?_ hγp
      (fun τ s => by simp only [X, hhp]) (fun τ s => by simp only [η, N, κ, R, hhp, hper]) hinj'
      ?_ ?_ ?_ ?_ ?_ (fun τ _ s => hdec τ s) hl0 hl1 hlink
    · refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact gh 2
      · exact gh 0
      · exact gh 3
      · exact gh 1
    · refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact gN.mul (gκ.mul (gh 0)).neg
      · exact gN.mul ((gh 0).add (gκ.mul (gh 2)))
      · exact gN.mul (gκ.mul (gh 1)).neg
      · exact gN.mul ((gh 1).add (gκ.mul (gh 3)))
    · intro τ _ s
      have : liouvilleForm (γ τ s) (X τ s) = R τ s / 2 := by
        rw [hγ]
        simp only [liouvilleForm, X, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this]; exact half_pos (hr' τ s)
    · intro τ _ s
      rw [LinearIndependent.pair_iff]
      intro a b hab
      rw [hγ] at hab
      have h0 : a * Γ τ s 2 + b * -h τ s 1 = 0 := congrFun hab 0
      have h1 : a * Γ τ s 0 + b * 0 = 0 := congrFun hab 1
      have h2 : a * Γ τ s 3 + b * h τ s 0 = 0 := congrFun hab 2
      have h3 : a * Γ τ s 1 + b * 0 = 0 := congrFun hab 3
      have ha : a = 0 := by
        have : a * R τ s = 0 := by
          simp only [R]
          linear_combination h τ s 0 * h0 + h τ s 1 * h2 - h τ s 2 * h1 - h τ s 3 * h3
        exact (mul_eq_zero.1 this).resolve_right (hR0 τ s)
      refine ⟨ha, ?_⟩
      have : b * N τ s = 0 := by
        rw [ha] at h0 h2
        simp only [N]; linear_combination h τ s 0 * h2 - h τ s 1 * h0
      exact (mul_eq_zero.1 this).resolve_right (hN0 τ s)
    · intro τ _ s
      have hk : κ τ s * R τ s = h τ s 0 * Γ τ s 0 + h τ s 1 * Γ τ s 1 :=
        div_mul_cancel₀ _ (hR0 τ s)
      rw [hγ]
      simp only [dot4, Fin.sum_univ_four, η, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      simp only [R] at hk
      linear_combination -(N τ s)⁻¹ * hk
    · intro τ _ s
      simp only [dot4, Fin.sum_univ_four, η, E, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · intro τ _ s
      have hk : (N τ s)⁻¹ * N τ s = 1 := inv_mul_cancel₀ (hN0 τ s)
      simp only [dot4, Fin.sum_univ_four, η, X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← hk]; simp only [N]; ring

end BirkhoffGlobalSection

open BirkhoffGlobalSection

open Set
open scoped ContDiff

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (m : ℤ) (Γ : ℝ → ℝ → Phase)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hmem : ∀ τ s, Γ τ s ∈ leftEnergyComponent μ c)
    (hinj : ∀ τ s t, Γ τ s 0 = Γ τ t 0 → Γ τ s 1 = Γ τ t 1 → ∃ n : ℤ, s = t + n)
    (hv : ∀ τ s, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1 = 0))
    (hd : ∀ τ s, ∃ a : ℝ, 0 < a ∧
      deriv (Γ τ) s 0 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 ∧
      deriv (Γ τ) s 1 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1)
    (γ : ℝ → ℝ → HryniewiczCriterion.R4)
    (hγ : ∀ τ s, γ τ s = ![Γ τ s 2, Γ τ s 0, Γ τ s 3, Γ τ s 1])
    (hl0 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 0 s) (deriv (γ 0) s))
    (hl1 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 1 s) (deriv (γ 1) s))
    (hdisk : ∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 0 s + ε • HryniewiczCriterion.quatQ2 (γ 0 s))) m) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle =
        range fun s => HryniewiczCriterion.radialNormalize (γ 1 s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 1 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 1 s + ε • HryniewiczCriterion.quatQ2 (γ 1 s))) m :=
  disk_and_linking_of_position_isotopy_aux μ c hμ0 hμ1 hc m Γ hΓ hper hmem hinj hv hd γ hγ hl0 hl1 hdisk hlink

end

namespace BirkhoffGlobalSection

open Set
open scoped ContDiff

/-- Knot invariants along an isotopy of simple position curves. Let `Γ` be a smooth family of
`1`-periodic loops on the selected component of the Levi-Civita energy level. Suppose that every position
curve `(z₁, z₂)` is simple, and that its velocity is a positive multiple of the nonzero position velocity
of the Hamiltonian field at the same point. Use the coordinates `(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`,
and suppose that the loops `Γ 0` and `Γ 1` are positively transverse to `ker λ₀`. If the radial projection
of `Γ 0` bounds a smoothly embedded closed disk in the unit sphere, then so does that of `Γ 1`. If `Γ 0`
has linking number `m` with its small push-offs along `Q₂`, then so does `Γ 1`. -/
theorem disk_and_linking_of_position_isotopy (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (m : ℤ) (Γ : ℝ → ℝ → Phase)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hmem : ∀ τ s, Γ τ s ∈ leftEnergyComponent μ c)
    (hinj : ∀ τ s t, Γ τ s 0 = Γ τ t 0 → Γ τ s 1 = Γ τ t 1 → ∃ n : ℤ, s = t + n)
    (hv : ∀ τ s, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1 = 0))
    (hd : ∀ τ s, ∃ a : ℝ, 0 < a ∧
      deriv (Γ τ) s 0 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 0 ∧
      deriv (Γ τ) s 1 = a * hamiltonianVectorField (leviCivitaHamiltonian μ c) (Γ τ s) 1)
    (γ : ℝ → ℝ → HryniewiczCriterion.R4)
    (hγ : ∀ τ s, γ τ s = ![Γ τ s 2, Γ τ s 0, Γ τ s 3, Γ τ s 1])
    (hl0 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 0 s) (deriv (γ 0) s))
    (hl1 : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (γ 1 s) (deriv (γ 1) s))
    (hdisk : ∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
    (hlink : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 0 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 0 s + ε • HryniewiczCriterion.quatQ2 (γ 0 s))) m) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle =
        range fun s => HryniewiczCriterion.radialNormalize (γ 1 s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (γ 1 s))
        (fun s => HryniewiczCriterion.radialNormalize
          (γ 1 s + ε • HryniewiczCriterion.quatQ2 (γ 1 s))) m := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc m Γ hΓ hper hmem hinj hv hd γ hγ hl0 hl1 hdisk hlink
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
