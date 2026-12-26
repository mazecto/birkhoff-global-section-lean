import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_pushOff_of_isotopy
import Theorems.Thm_HryniewiczCriterion_exists_spanning_disk_of_isotopy
import Theorems.Thm_HryniewiczCriterion_linearIndependent_of_liouvilleForm_pos
import Theorems.Thm_HryniewiczCriterion_isLinkingNumber_hopf_pushOff

section




namespace HryniewiczCriterion

open Set
open scoped ContDiff

namespace T116C

private theorem cs_eq {a b : ℝ} (h1 : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b))
    (h2 : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b)) : ∃ n : ℤ, a = b + n := by
  have h : Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * b : ℝ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, h1]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, h2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h3 := congrArg Complex.im hn
  simp at h3
  have hp : 2 * Real.pi ≠ 0 := by positivity
  apply mul_left_cancel₀ hp; linarith

/-- The unit circle in the first complex line bounds a disk. -/
private theorem hopf_disk : ∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
    e '' unitCircle = range fun s : ℝ => radialNormalize
      ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] := by
  let G : Plane → R4 := fun u => ![u 0, u 1, 1 - (u 0 ^ 2 + u 1 ^ 2), 0]
  let N : Plane → ℝ := fun u => u 0 ^ 2 + u 1 ^ 2 + (1 - (u 0 ^ 2 + u 1 ^ 2)) ^ 2
  have hN : ∀ u, 0 < N u := by
    intro u
    simp only [N]
    nlinarith [sq_nonneg (u 0 ^ 2 + u 1 ^ 2 - 1 / 2)]
  let d : Plane → R4 := fun u => (Real.sqrt (N u))⁻¹ • G u
  have hc0 : ContDiff ℝ ∞ (fun u : Plane => u 0) := contDiff_apply ℝ ℝ 0
  have hc1 : ContDiff ℝ ∞ (fun u : Plane => u 1) := contDiff_apply ℝ ℝ 1
  have hq : ContDiff ℝ ∞ (fun u : Plane => u 0 ^ 2 + u 1 ^ 2) := (hc0.pow 2).add (hc1.pow 2)
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact contDiff_const.sub hq
    · exact contDiff_const
  have hNs : ContDiff ℝ ∞ N := hq.add ((contDiff_const.sub hq).pow 2)
  have hsq : ContDiff ℝ ∞ (fun u => Real.sqrt (N u)) := hNs.sqrt fun u => (hN u).ne'
  have hsp : ∀ u, 0 < Real.sqrt (N u) := fun u => Real.sqrt_pos.2 (hN u)
  have hds : ContDiff ℝ ∞ d := (hsq.inv fun u => (hsp u).ne').smul hGs
  have hdS : ∀ u, dot4 (d u) (d u) = 1 := by
    intro u
    have h1 : (Real.sqrt (N u))⁻¹ ^ 2 * N u = 1 := by
      rw [inv_pow, Real.sq_sqrt (hN u).le, inv_mul_cancel₀ (hN u).ne']
    have h2 : dot4 (d u) (d u) = (Real.sqrt (N u))⁻¹ ^ 2 * N u := by
      simp [d, G, N, dot4, Fin.sum_univ_four]; ring
    exact h2.trans h1
  -- scaling and `G`
  have hGd : ∀ u, G u = Real.sqrt (N u) • d u := by
    intro u; simp only [d]; rw [smul_smul, mul_inv_cancel₀ (hsp u).ne', one_smul]
  have hdinj : Function.Injective d := by
    intro u v h
    set a := (Real.sqrt (N u))⁻¹ with ha
    set b := (Real.sqrt (N v))⁻¹ with hb
    have hap : 0 < a := inv_pos.2 (hsp u)
    have hbp : 0 < b := inv_pos.2 (hsp v)
    have h0 : a * u 0 = b * v 0 := congrFun h 0
    have h2 : a * (u 1) = b * (v 1) := congrFun h 1
    have h3 : a * (1 - (u 0 ^ 2 + u 1 ^ 2)) = b * (1 - (v 0 ^ 2 + v 1 ^ 2)) := congrFun h 2
    have hab : a = b := by
      have e1 : u 0 = b / a * v 0 := by field_simp; linarith
      have e2 : u 1 = b / a * v 1 := by field_simp; linarith
      rw [e1, e2] at h3
      have h4 : (a - b) * (a + b * (v 0 ^ 2 + v 1 ^ 2)) = 0 := by
        field_simp at h3
        nlinarith [h3]
      have h5 : 0 < a + b * (v 0 ^ 2 + v 1 ^ 2) := by positivity
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact absurd h h5.ne'
    rw [hab] at h0 h2
    ext i; fin_cases i
    · exact mul_left_cancel₀ hbp.ne' h0
    · have := mul_left_cancel₀ hbp.ne' h2
      exact this
  have hdd : ∀ u, Function.Injective (fderiv ℝ d u) := by
    intro u
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdu : HasFDerivAt d (fderiv ℝ d u) u := (hds.differentiable (by simp) u).hasFDerivAt
    have hsu : HasFDerivAt (fun u => Real.sqrt (N u)) (fderiv ℝ (fun u => Real.sqrt (N u)) u) u :=
      (hsq.differentiable (by simp) u).hasFDerivAt
    have h1 := (hsu.smul hdu).congr_of_eventuallyEq (f₁ := G) (Filter.Eventually.of_forall hGd)
    have h2 : fderiv ℝ G u v = (fderiv ℝ (fun u => Real.sqrt (N u)) u v / Real.sqrt (N u)) • G u := by
      rw [h1.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hv, smul_zero,
        zero_add, ContinuousLinearMap.smulRight_apply]
      simp only [d, smul_smul, div_eq_mul_inv]
    set k := fderiv ℝ (fun u => Real.sqrt (N u)) u v / Real.sqrt (N u)
    have hcoord : ∀ i, HasFDerivAt (fun u => G u i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ G u)) u := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp u
        (hGs.differentiable (by simp) u).hasFDerivAt
    have p0 : HasFDerivAt (𝕜 := ℝ) (fun u : Plane => u 0) (ContinuousLinearMap.proj 0) u :=
      hasFDerivAt_apply 0 u
    have p1 : HasFDerivAt (𝕜 := ℝ) (fun u : Plane => u 1) (ContinuousLinearMap.proj 1) u :=
      hasFDerivAt_apply 1 u
    have g0 : v 0 = k * u 0 := by
      have := congrArg (fun L => L v) ((hcoord 0).unique p0)
      simp only [ContinuousLinearMap.comp_apply, h2] at this
      simpa [G] using this.symm
    have g1 : v 1 = k * u 1 := by
      have := congrArg (fun L => L v) ((hcoord 1).unique p1)
      simp only [ContinuousLinearMap.comp_apply, h2] at this
      simpa [G] using this.symm
    have g3 : -(2 * u 0 * v 0 + 2 * u 1 * v 1) = k * (1 - (u 0 ^ 2 + u 1 ^ 2)) := by
      have h4 := ((p0.pow 2).add (p1.pow 2)).const_sub 1
      have := congrArg (fun L => L v) ((hcoord 2).unique h4)
      simp only [ContinuousLinearMap.comp_apply, h2] at this
      have h' : k * (1 - (u 0 ^ 2 + u 1 ^ 2)) = -(2 * u 0 * v 0 + 2 * u 1 * v 1) := by
        simpa [G, add_comm] using this
      exact h'.symm
    have hk : k = 0 := by
      rw [g0, g1] at g3
      have h5 : k * (1 + (u 0 ^ 2 + u 1 ^ 2)) = 0 := by nlinarith [g3]
      rcases mul_eq_zero.1 h5 with h | h
      · exact h
      · nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i; fin_cases i
    · simpa [hk] using g0
    · simpa [hk] using g1
  have hdc : ∀ u ∈ unitCircle, d u = ![u 0, u 1, 0, 0] := by
    intro u hu
    have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
    have : N u = 1 := by simp only [N, hu']; norm_num
    simp only [d, this, Real.sqrt_one, inv_one, one_smul, G, hu', sub_self]
  refine ⟨d, ⟨hds, hdinj.injOn, fun u _ => hdd u⟩, fun u => by rw [euclidNorm, hdS, Real.sqrt_one], ?_⟩
  have hn : ∀ s : ℝ, radialNormalize ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] =
      ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] := by
    intro s
    have : dot4 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0]
        ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] = 1 := by
      simp [dot4, Fin.sum_univ_four]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
    rw [radialNormalize, euclidNorm, this, Real.sqrt_one, inv_one, one_smul]
  ext v; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
    have hn1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show u 0 * u 0 + u 1 * u 1 = 1 by linarith,
        Real.sqrt_one]
    refine ⟨Complex.arg ⟨u 0, u 1⟩ / (2 * Real.pi), ?_⟩
    have e : 2 * Real.pi * (Complex.arg ⟨u 0, u 1⟩ / (2 * Real.pi)) = Complex.arg ⟨u 0, u 1⟩ := by
      have : 2 * Real.pi ≠ 0 := by positivity
      field_simp
    have h1 := Complex.norm_mul_cos_arg (⟨u 0, u 1⟩ : ℂ)
    have h2 := Complex.norm_mul_sin_arg (⟨u 0, u 1⟩ : ℂ)
    rw [hn1, one_mul] at h1 h2
    show radialNormalize _ = _
    rw [hn, e, h1, h2, hdc u hu]
  · rintro ⟨s, rfl⟩
    have hu : (![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] : Plane) ∈ unitCircle := by
      show _ ^ 2 + _ ^ 2 = (1 : ℝ)
      simp
    refine ⟨_, hu, ?_⟩
    show _ = radialNormalize _
    rw [hn, hdc _ hu]; rfl

/-- Both properties of a loop. -/
private def Good (γ : ℝ → R4) : Prop :=
  (∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (γ s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) (-1)

private theorem Q2_contDiff : ContDiff ℝ ∞ quatQ2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact contDiff_apply ℝ ℝ 3
  · exact contDiff_apply ℝ ℝ 2
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact (contDiff_apply ℝ ℝ 0).neg

private theorem good_isotopy (Γ : ℝ → ℝ → R4) (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ))
    (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < liouvilleForm (Γ τ s) (deriv (Γ τ) s))
    (h : Good (Γ 0)) : Good (Γ 1) := by
  have hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ
      ![Γ τ s, deriv (Γ τ) s, quatQ2 (Γ τ s)] := fun τ hτ s => by
    have := linearIndependent_of_liouvilleForm_pos (hl τ hτ s) (a := 1) (b := 0) one_pos
    simpa using this
  obtain ⟨⟨e, h1, h2, h3⟩, ε₂, h4, h5⟩ := h
  refine ⟨exists_spanning_disk_of_isotopy Γ hΓ hper hinj (fun τ hτ s => ?_) e h1 h2 h3, ?_⟩
  · have := (hli τ hτ s).comp ![(0 : Fin 3), 1] (by decide)
    convert this using 1
    ext i; fin_cases i <;> rfl
  · obtain ⟨ε₁, h6, H⟩ := isLinkingNumber_pushOff_of_isotopy Γ (fun τ s => quatQ2 (Γ τ s)) hΓ
      (Q2_contDiff.comp hΓ) hper (fun τ s => by simp only [hper]) hinj hli
    exact ⟨min ε₁ ε₂, lt_min h6 h4, fun ε h0 hε =>
      H ε h0 (hε.trans_le (min_le_left _ _)) _ (h5 ε h0 (hε.trans_le (min_le_right _ _)))⟩

private theorem lin_cd {f g : ℝ → ℝ} {t f' g' : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (a b : ℝ) :
    HasDerivAt (fun s => a * f s + b * g s) (a * f' + b * g') t :=
  (hf.const_mul a).add (hg.const_mul b)

private theorem eq_one_of_sq {m N : ℝ} (hm : 0 < m) (hN : 0 < N) (h : N = m ^ 2 * N) : m = 1 := by
  have : m ^ 2 = 1 := by
    have h2 : (m ^ 2 - 1) * N = 0 := by linarith
    have := (mul_eq_zero.1 h2).resolve_right hN.ne'
    linarith
  nlinarith

end T116C

open T116C

private theorem disk_and_linking_of_loop_over_circle_aux (r α : ℝ) (hr : 0 < r) (w₁ w₂ : ℝ → ℝ)
    (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (hp₁ : ∀ s, w₁ (s + 1) = w₁ s)
    (hp₂ : ∀ s, w₂ (s + 1) = w₂ s) (γ : ℝ → R4)
    (hγ : ∀ s, γ s = ![w₁ s, r * Real.cos (2 * Real.pi * s + α), w₂ s,
      r * Real.sin (2 * Real.pi * s + α)])
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s)) : Good γ := by
  have hpi := Real.pi_pos
  let C : ℝ → ℝ := fun s => Real.cos (2 * Real.pi * s)
  let S : ℝ → ℝ := fun s => Real.sin (2 * Real.pi * s)
  have hCS : ∀ s, C s ^ 2 + S s ^ 2 = 1 := fun s => Real.cos_sq_add_sin_sq _
  have hlin : ∀ s, HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hCd : ∀ s, HasDerivAt C (-(2 * Real.pi) * S s) s := fun s =>
    (hlin s).cos.congr_deriv (by simp only [S]; ring)
  have hSd : ∀ s, HasDerivAt S (2 * Real.pi * C s) s := fun s =>
    (hlin s).sin.congr_deriv (by simp only [C]; ring)
  have hCp : ∀ s, C (s + 1) = C s := fun s => by
    simp only [C]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hSp : ∀ s, S (s + 1) = S s := fun s => by
    simp only [S]; rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hCs : ContDiff ℝ ∞ C := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hSs : ContDiff ℝ ∞ S := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have ac : ∀ s, Real.cos (2 * Real.pi * s + α) = Real.cos α * C s - Real.sin α * S s := fun s => by
    rw [Real.cos_add]; simp only [C, S]; ring
  have as : ∀ s, Real.sin (2 * Real.pi * s + α) = Real.cos α * S s + Real.sin α * C s := fun s => by
    rw [Real.sin_add]; simp only [C, S]; ring
  have hcs := Real.sin_sq_add_cos_sq α
  -- first isotopy: linear Hopf circles
  let a₀ : ℝ → ℝ := fun τ => 1 - τ - τ * (r * Real.sin α)
  let a₁ : ℝ → ℝ := fun τ => τ * (r * Real.cos α)
  let b₀ : ℝ → ℝ := fun τ => τ * (r * Real.cos α)
  let b₁ : ℝ → ℝ := fun τ => τ * (r * Real.sin α)
  have ha₀ : ContDiff ℝ ∞ a₀ := by simp only [a₀]; fun_prop
  have ha₁ : ContDiff ℝ ∞ a₁ := by simp only [a₁]; fun_prop
  have hb₀ : ContDiff ℝ ∞ b₀ := by simp only [b₀]; fun_prop
  have hb₁ : ContDiff ℝ ∞ b₁ := by simp only [b₁]; fun_prop
  let Γ : ℝ → ℝ → R4 := fun τ s => ![a₀ τ * C s + -a₁ τ * S s, a₁ τ * C s + a₀ τ * S s,
    b₀ τ * C s + -b₁ τ * S s, b₁ τ * C s + b₀ τ * S s]
  let M : ℝ → ℝ := fun τ => a₀ τ ^ 2 + a₁ τ ^ 2 + b₀ τ ^ 2 + b₁ τ ^ 2
  have hM : ∀ τ, 0 < M τ := by
    intro τ
    have e : b₀ τ ^ 2 + b₁ τ ^ 2 = (τ * r) ^ 2 := by
      simp only [b₀, b₁]; linear_combination (τ * r) ^ 2 * hcs
    by_cases h : τ = 0
    · simp only [M, a₀, a₁, b₀, b₁, h]; norm_num
    · have : 0 < (τ * r) ^ 2 := by positivity
      simp only [M]; nlinarith [sq_nonneg (a₀ τ), sq_nonneg (a₁ τ)]
  have hC2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.2 := hCs.comp contDiff_snd
  have hS2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.2 := hSs.comp contDiff_snd
  have hfst : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 :=
    fun h => h.comp contDiff_fst
  have hcirc : Good (Γ 1) := by
    refine good_isotopy Γ ?_ ?_ ?_ ?_ ?_
    · refine contDiff_pi.2 fun i => ?_
      fin_cases i
      · exact ((hfst ha₀).mul hC2).add ((hfst ha₁).neg.mul hS2)
      · exact ((hfst ha₁).mul hC2).add ((hfst ha₀).mul hS2)
      · exact ((hfst hb₀).mul hC2).add ((hfst hb₁).neg.mul hS2)
      · exact ((hfst hb₁).mul hC2).add ((hfst hb₀).mul hS2)
    · intro τ s; simp only [Γ, hCp, hSp]
    · intro τ _ s t m hm he
      have h0 : a₀ τ * C s + -a₁ τ * S s = m * (a₀ τ * C t + -a₁ τ * S t) := congrFun he 0
      have h1 : a₁ τ * C s + a₀ τ * S s = m * (a₁ τ * C t + a₀ τ * S t) := congrFun he 1
      have h2 : b₀ τ * C s + -b₁ τ * S s = m * (b₀ τ * C t + -b₁ τ * S t) := congrFun he 2
      have h3 : b₁ τ * C s + b₀ τ * S s = m * (b₁ τ * C t + b₀ τ * S t) := congrFun he 3
      have e1 : M τ * C s = M τ * (m * C t) := by
        simp only [M]; linear_combination a₀ τ * h0 + a₁ τ * h1 + b₀ τ * h2 + b₁ τ * h3
      have e2 : M τ * S s = M τ * (m * S t) := by
        simp only [M]; linear_combination -a₁ τ * h0 + a₀ τ * h1 - b₁ τ * h2 + b₀ τ * h3
      have f1 := mul_left_cancel₀ (hM τ).ne' e1
      have f2 := mul_left_cancel₀ (hM τ).ne' e2
      have hm1 : m = 1 := eq_one_of_sq hm one_pos (by
        have := hCS s; rw [f1, f2] at this; nlinarith [hCS t])
      rw [hm1, one_mul] at f1 f2
      exact cs_eq f1 f2
    · intro τ _ s
      have hD : HasDerivAt (Γ τ) ![a₀ τ * (-(2 * Real.pi) * S s) + -a₁ τ * (2 * Real.pi * C s),
          a₁ τ * (-(2 * Real.pi) * S s) + a₀ τ * (2 * Real.pi * C s),
          b₀ τ * (-(2 * Real.pi) * S s) + -b₁ τ * (2 * Real.pi * C s),
          b₁ τ * (-(2 * Real.pi) * S s) + b₀ τ * (2 * Real.pi * C s)] s := by
        rw [hasDerivAt_pi]; intro i
        fin_cases i
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
      have e : liouvilleForm (Γ τ s) (deriv (Γ τ) s) = Real.pi * M τ := by
        rw [hD.deriv]
        trans Real.pi * M τ * (C s ^ 2 + S s ^ 2)
        · simp only [liouvilleForm, Γ, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        · rw [hCS, mul_one]
      rw [e]; exact mul_pos hpi (hM τ)
    · have e : Γ 0 = fun s : ℝ => ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] := by
        ext s i
        fin_cases i <;> simp [Γ, a₀, a₁, b₀, b₁, C, S]
      rw [e]; exact ⟨hopf_disk, isLinkingNumber_hopf_pushOff⟩
  -- second isotopy: the circle in the `p`-plane is fixed
  have hγs : ContDiff ℝ ∞ γ := by
    have : γ = fun s => ![w₁ s, r * Real.cos (2 * Real.pi * s + α), w₂ s,
      r * Real.sin (2 * Real.pi * s + α)] := funext hγ
    rw [this]; refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hw₁
    · show ContDiff ℝ ∞ fun s : ℝ => r * Real.cos (2 * Real.pi * s + α)
      fun_prop
    · exact hw₂
    · show ContDiff ℝ ∞ fun s : ℝ => r * Real.sin (2 * Real.pi * s + α)
      fun_prop
  have h1s : ContDiff ℝ ∞ (Γ 1) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.mul hCs).add (contDiff_const.mul hSs)
    · exact (contDiff_const.mul hCs).add (contDiff_const.mul hSs)
    · exact (contDiff_const.mul hCs).add (contDiff_const.mul hSs)
    · exact (contDiff_const.mul hCs).add (contDiff_const.mul hSs)
  have hq1 : ∀ s, Γ 1 s 1 = γ s 1 := fun s => by
    rw [hγ]; show a₁ 1 * C s + a₀ 1 * S s = r * Real.cos _
    rw [ac]; simp only [a₀, a₁]; ring
  have hq3 : ∀ s, Γ 1 s 3 = γ s 3 := fun s => by
    rw [hγ]; show b₁ 1 * C s + b₀ 1 * S s = r * Real.sin _
    rw [as]; simp only [b₀, b₁]; ring
  let Δ : ℝ → ℝ → R4 := fun τ s => (1 - τ) • Γ 1 s + τ • γ s
  have hΔ1 : ∀ τ s, Δ τ s 1 = r * Real.cos (2 * Real.pi * s + α) := fun τ s => by
    show (1 - τ) * Γ 1 s 1 + τ * γ s 1 = _
    rw [hq1, hγ]; show (1 - τ) * (r * _) + τ * (r * _) = _; ring
  have hΔ3 : ∀ τ s, Δ τ s 3 = r * Real.sin (2 * Real.pi * s + α) := fun τ s => by
    show (1 - τ) * Γ 1 s 3 + τ * γ s 3 = _
    rw [hq3, hγ]; show (1 - τ) * (r * _) + τ * (r * _) = _; ring
  have hΔ : Good (Δ 1) := by
    refine good_isotopy Δ ?_ ?_ ?_ ?_ ?_
    · exact ((contDiff_const.sub contDiff_fst).smul (h1s.comp contDiff_snd)).add
        (contDiff_fst.smul (hγs.comp contDiff_snd))
    · intro τ s
      have e1 : Γ 1 (s + 1) = Γ 1 s := by simp only [Γ, hCp, hSp]
      have e2 : γ (s + 1) = γ s := by
        rw [hγ, hγ, hp₁, hp₂, show 2 * Real.pi * (s + 1) + α = 2 * Real.pi * s + α + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp only [Δ, e1, e2]
    · intro τ _ s t m hm he
      have h1 : Δ τ s 1 = m * Δ τ t 1 := congrFun he 1
      have h3 : Δ τ s 3 = m * Δ τ t 3 := congrFun he 3
      rw [hΔ1, hΔ1] at h1
      rw [hΔ3, hΔ3] at h3
      have f1 : Real.cos (2 * Real.pi * s + α) = m * Real.cos (2 * Real.pi * t + α) :=
        mul_left_cancel₀ hr.ne' (by linarith)
      have f3 : Real.sin (2 * Real.pi * s + α) = m * Real.sin (2 * Real.pi * t + α) :=
        mul_left_cancel₀ hr.ne' (by linarith)
      have hm1 : m = 1 := eq_one_of_sq hm one_pos (by
        have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * s + α)
        rw [f1, f3] at h4
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t + α)])
      rw [hm1, one_mul] at f1 f3
      have e1 : C s = C t := by
        have hs : ∀ s, C s = Real.cos α * Real.cos (2 * Real.pi * s + α) +
            Real.sin α * Real.sin (2 * Real.pi * s + α) := fun s => by
          rw [ac, as]; linear_combination -(C s) * hcs
        rw [hs, hs t, f1, f3]
      have e2 : S s = S t := by
        have hs : ∀ s, S s = Real.cos α * Real.sin (2 * Real.pi * s + α) -
            Real.sin α * Real.cos (2 * Real.pi * s + α) := fun s => by
          rw [ac, as]; linear_combination -(S s) * hcs
        rw [hs, hs t, f1, f3]
      exact cs_eq e1 e2
    · intro τ hτ s
      have d1 := (h1s.differentiable (by simp) s).hasDerivAt
      have d2 := (hγs.differentiable (by simp) s).hasDerivAt
      have hD : HasDerivAt (Δ τ) ((1 - τ) • deriv (Γ 1) s + τ • deriv γ s) s :=
        (d1.const_smul (1 - τ)).add (d2.const_smul τ)
      have q1 : deriv (Γ 1) s 1 = deriv γ s 1 := by
        have h2 := hasDerivAt_pi.1 d1 1
        have h3 := hasDerivAt_pi.1 d2 1
        simp only [hq1] at h2; exact h2.unique h3
      have q3 : deriv (Γ 1) s 3 = deriv γ s 3 := by
        have h2 := hasDerivAt_pi.1 d1 3
        have h3 := hasDerivAt_pi.1 d2 3
        simp only [hq3] at h2; exact h2.unique h3
      have e : liouvilleForm (Δ τ s) (deriv (Δ τ) s) =
          (1 - τ) * liouvilleForm (Γ 1 s) (deriv (Γ 1) s) + τ * liouvilleForm (γ s) (deriv γ s) := by
        rw [hD.deriv]
        simp only [liouvilleForm, Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q1, q3, hq1, hq3]
        ring
      have hD1 : HasDerivAt (Γ 1) ![a₀ 1 * (-(2 * Real.pi) * S s) + -a₁ 1 * (2 * Real.pi * C s),
          a₁ 1 * (-(2 * Real.pi) * S s) + a₀ 1 * (2 * Real.pi * C s),
          b₀ 1 * (-(2 * Real.pi) * S s) + -b₁ 1 * (2 * Real.pi * C s),
          b₁ 1 * (-(2 * Real.pi) * S s) + b₀ 1 * (2 * Real.pi * C s)] s := by
        rw [hasDerivAt_pi]; intro i
        fin_cases i
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
        · exact lin_cd (hCd s) (hSd s) _ _
      have e1 : liouvilleForm (Γ 1 s) (deriv (Γ 1) s) = Real.pi * M 1 := by
        rw [hD1.deriv]
        trans Real.pi * M 1 * (C s ^ 2 + S s ^ 2)
        · simp only [liouvilleForm, Γ, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        · rw [hCS, mul_one]
      rw [e, e1]
      have h5 := mul_pos hpi (hM 1)
      have h6 := hl s
      rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h]; linarith
      · have := mul_pos h h6
        have := mul_nonneg (sub_nonneg.2 hτ.2) h5.le
        linarith
    · have : Δ 0 = Γ 1 := by ext1 s; simp [Δ]
      rw [this]; exact hcirc
  have : Δ 1 = γ := by ext1 s; simp [Δ]
  rwa [this] at hΔ

end HryniewiczCriterion

open HryniewiczCriterion

open Set
open scoped ContDiff

private theorem solution (r α : ℝ) (hr : 0 < r) (w₁ w₂ : ℝ → ℝ)
    (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (hp₁ : ∀ s, w₁ (s + 1) = w₁ s)
    (hp₂ : ∀ s, w₂ (s + 1) = w₂ s) (γ : ℝ → R4)
    (hγ : ∀ s, γ s = ![w₁ s, r * Real.cos (2 * Real.pi * s + α), w₂ s,
      r * Real.sin (2 * Real.pi * s + α)])
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s)) :
    (∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (γ s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) (-1) :=
  disk_and_linking_of_loop_over_circle_aux r α hr w₁ w₂ hw₁ hw₂ hp₁ hp₂ γ hγ hl

end

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Transverse loops over a round circle. Let `γ` be a smooth `1`-periodic loop in `ℝ⁴` whose
`(p₁, p₂)`-part runs once counterclockwise around a round circle of radius `r > 0`. If `γ` is positively
transverse to `ker λ₀`, then its radial projection bounds a smoothly embedded closed disk in the unit
sphere, and `γ` has linking number `-1` with its small push-offs along `Q₂ γ`. -/
theorem disk_and_linking_of_loop_over_circle (r α : ℝ) (hr : 0 < r) (w₁ w₂ : ℝ → ℝ)
    (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (hp₁ : ∀ s, w₁ (s + 1) = w₁ s)
    (hp₂ : ∀ s, w₂ (s + 1) = w₂ s) (γ : ℝ → R4)
    (hγ : ∀ s, γ s = ![w₁ s, r * Real.cos (2 * Real.pi * s + α), w₂ s,
      r * Real.sin (2 * Real.pi * s + α)])
    (hl : ∀ s, 0 < liouvilleForm (γ s) (deriv γ s)) :
    (∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (γ s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsLinkingNumber (fun s => radialNormalize (γ s))
        (fun s => radialNormalize (γ s + ε • quatQ2 (γ s))) (-1) := by
  first
  | exact _root_.solution r α hr w₁ w₂ hw₁ hw₂ hp₁ hp₂ γ hγ hl
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
