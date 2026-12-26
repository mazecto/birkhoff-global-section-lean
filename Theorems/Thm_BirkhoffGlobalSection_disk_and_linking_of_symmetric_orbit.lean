import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Theorems.Thm_BirkhoffGlobalSection_left_component_velocity_fibre
import Theorems.Thm_BirkhoffGlobalSection_disk_and_linking_of_position_isotopy
import Theorems.Thm_HryniewiczCriterion_disk_and_linking_of_loop_over_circle
import Theorems.Thm_PlanarIsotopy_exists_isotopy_of_strictMono_sq

section




namespace BirkhoffGlobalSection

open Set Filter Topology
open scoped ContDiff

namespace T116O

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

private theorem hvf_smooth (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField (leviCivitaHamiltonian μ c)) s := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (leviCivitaHamiltonian μ c)) s :=
    (leviCivita_smoothAt_of_secondCollisionFree μ c s hD).fderiv_right (by simp)
  have h2 : ∀ j, ContDiffAt ℝ ∞ (fun x => partialDerivative (leviCivitaHamiltonian μ c) x j) s :=
    fun j => h1.clm_apply contDiffAt_const
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact h2 2
  · exact h2 3
  · exact (h2 0).neg
  · exact (h2 1).neg

/-- Trajectories are smooth. -/
private theorem traj_smooth (X : Phase → Phase) (γ : ℝ → Phase) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hX : ∀ t, ContDiffAt ℝ ∞ X (γ t)) : ContDiff ℝ ∞ γ := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  | succ n ih =>
    have h1 : deriv γ = fun t => X (γ t) := funext fun t => (hγ t).deriv
    have h2 : ContDiff ℝ n (fun t => X (γ t)) := contDiff_iff_contDiffAt.2 fun t =>
      ((hX t).of_le (by exact_mod_cast le_top)).comp t ih.contDiffAt
    push_cast
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun t => (hγ t).differentiableAt, by simp, by rw [h1]; exact h2⟩

/-- The family of position curves: from a small round circle to the given curve. -/
private theorem family (μ c : ℝ) (hμ1 : μ < 1) (T : ℝ) (hT : 0 < T) (D W : ℝ → ℝ → ℝ)
    (hD : ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2)
    (hW : ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y)) (Z : ℝ → ℂ) (hZs : ContDiff ℝ ∞ Z)
    (h1 : ∀ t, Z (t + 2 * T) = -Z t) (h2 : ∀ t, Z (-t) = -(starRingEnd ℂ) (Z t))
    (h3 : ∀ t, Z t ≠ 0) (h4 : ∀ t, deriv Z t ≠ 0)
    (h5 : StrictMonoOn (fun t => (Z t ^ 2).re) (Icc 0 T)) (h6 : ∀ t ∈ Ioo 0 T, (Z t ^ 2).im < 0)
    (hray : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, 0 < D (t * (Z r).re) (t * (Z r).im) ∧
      0 < W (t * (Z r).re) (t * (Z r).im)) :
    ∃ G : ℝ × ℝ → ℂ, ∃ a α : ℝ, 0 < a ∧ ContDiff ℝ ∞ G ∧ (∀ τ s, G (τ, s + 1) = G (τ, s)) ∧
      (∀ τ s t, G (τ, s) = G (τ, t) → ∃ n : ℤ, s = t + n) ∧
      (∀ τ s, fderiv ℝ G (τ, s) (0, 1) ≠ 0) ∧
      (∀ τ s, ∀ t ∈ Icc (0 : ℝ) 1, 0 < D (t * (G (τ, s)).re) (t * (G (τ, s)).im) ∧
        0 < W (t * (G (τ, s)).re) (t * (G (τ, s)).im)) ∧
      (∀ s, G (1, s) = Z (4 * T * s)) ∧
      (∀ s, G (0, s) = a * Complex.exp ((2 * Real.pi * s + α : ℝ) * Complex.I)) ∧
      ∀ s, 4 * (a ^ 2) ^ 3 < W (G (0, s)).re (G (0, s)).im := by
  obtain ⟨F, hF, hFa, hF0, hFi, hFd, hFZ, u, hu, hFu⟩ :=
    PlanarIsotopy.exists_isotopy_of_strictMono_sq T hT Z hZs h1 h2 h3 h4 h5 h6
  have hDs : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2 := by simp only [hD]; fun_prop
  have hWs : ∀ p : ℝ × ℝ, 0 < D p.1 p.2 → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2) p := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (D p.1 p.2)) p :=
      hDs.contDiffAt.sqrt hp.ne'
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * (p.1 ^ 2 + p.2 ^ 2) * p.2 + μ * p.2) ^ 2 +
      (-(2 * (p.1 ^ 2 + p.2 ^ 2) * p.1) + μ * p.1) ^ 2 - 2 * c * (p.1 ^ 2 + p.2 ^ 2) + (1 - μ) := by
      fun_prop
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * μ * (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have h4 : (fun p : ℝ × ℝ => W p.1 p.2) = _ := funext fun p => hW p.1 p.2
    rw [h4]
    exact h2.contDiffAt.add (h3.contDiffAt.div h1 (Real.sqrt_pos.2 hp).ne')
  have hD0 : D 0 0 = 1 := by rw [hD]; norm_num
  have hW0 : W 0 0 = 1 - μ := by rw [hW]; simp
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ x y : ℝ, |x| < δ → |y| < δ →
      0 < D x y ∧ 0 < W x y ∧ 4 * (x ^ 2 + y ^ 2) ^ 3 < W x y := by
    have c1 : ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (0, 0) := hDs.continuous.continuousAt
    have c2 : ContinuousAt (fun p : ℝ × ℝ => W p.1 p.2) (0, 0) :=
      (hWs (0, 0) (by rw [hD0]; norm_num)).continuousAt
    have c3 : ContinuousAt (fun p : ℝ × ℝ => W p.1 p.2 - 4 * (p.1 ^ 2 + p.2 ^ 2) ^ 3) (0, 0) :=
      c2.sub (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * (p.1 ^ 2 + p.2 ^ 2) ^ 3).continuousAt
    have e1 := c1.eventually (lt_mem_nhds (show (0 : ℝ) < D 0 0 by rw [hD0]; norm_num))
    have e2 := c2.eventually (lt_mem_nhds (show (0 : ℝ) < W 0 0 by rw [hW0]; linarith))
    have e3 := c3.eventually (lt_mem_nhds (show (0 : ℝ) < W 0 0 - 4 * ((0 : ℝ) ^ 2 + 0 ^ 2) ^ 3 by
      rw [hW0]; norm_num; linarith))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
    refine ⟨δ, hδ, fun x y hx hy => ?_⟩
    have := h (y := (x, y)) (by
      rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]; exact max_lt hx hy)
    exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
  have hFper : ∀ l t, F (l, t + 4 * T) = F (l, t) := fun l t => by
    rw [show t + 4 * T = t + 2 * T + 2 * T by ring, hFa, hFa, neg_neg]
  obtain ⟨B, hB0, hB⟩ : ∃ B > 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, ‖F (l, t)‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 (4 * T))
      ).exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max B 1, lt_max_of_lt_right one_pos, fun l hl t => ?_⟩
    have hp : Function.Periodic (fun t => F (l, t)) (4 * T) := hFper l
    obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ (by linarith) t
    rw [hyt]; exact (hB (l, y) ⟨hl, Ico_subset_Icc_self hy⟩).trans (le_max_left _ _)
  let a : ℝ := min 1 (δ / (2 * B))
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haB : a * B < δ := by
    have : a * B ≤ δ / (2 * B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB0.le
    have e : δ / (2 * B) * B = δ / 2 := by field_simp
    linarith
  -- the family of position curves
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : ∀ l, 0 ≤ σ l := Real.smoothTransition.nonneg
  have hσ1 : ∀ l, σ l ≤ 1 := Real.smoothTransition.le_one
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let k : ℝ → ℝ := fun τ => a + (1 - a) * σ (2 * τ - 1)
  let l : ℝ → ℝ := fun τ => 1 - σ (2 * τ)
  have hks : ContDiff ℝ ∞ k := contDiff_const.add (contDiff_const.mul
    (hσs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hls : ContDiff ℝ ∞ l := contDiff_const.sub (hσs.comp (contDiff_const.mul contDiff_id))
  have hka : ∀ τ, a ≤ k τ := fun τ => by
    have := mul_nonneg (sub_nonneg.2 ha1) (hσ0 (2 * τ - 1)); simp only [k]; linarith
  have hk0 : ∀ τ, 0 < k τ := fun τ => ha0.trans_le (hka τ)
  have hk1 : ∀ τ, k τ ≤ 1 := fun τ => by
    have := mul_le_mul_of_nonneg_left (hσ1 (2 * τ - 1)) (sub_nonneg.2 ha1); simp only [k]; linarith
  have hlI : ∀ τ, l τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨by simp only [l]; linarith [hσ1 (2 * τ)], by simp only [l]; linarith [hσ0 (2 * τ)]⟩
  let G : ℝ × ℝ → ℂ := fun p => (k p.1 : ℂ) * F (l p.1, 4 * T * p.2)
  have hGs : ContDiff ℝ ∞ G := (Complex.ofRealCLM.contDiff.comp (hks.comp contDiff_fst)).mul
    (hF.comp ((hls.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
  have hGd : ∀ τ s, HasDerivAt (fun s => G (τ, s)) (fderiv ℝ G (τ, s) (0, 1)) s := fun τ s =>
    (hGs.differentiable (by simp) (τ, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s))
  have hFD : ∀ l t, HasDerivAt (fun t => F (l, t)) (deriv (fun t => F (l, t)) t) t := fun l t =>
    ((hF.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (l, t))).differentiable
      (by simp) t).hasDerivAt
  have hlinD : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 4 * T * s) (4 * T) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (4 * T)
  have hG'e : ∀ τ s, fderiv ℝ G (τ, s) (0, 1) =
      (k τ : ℂ) * ((4 * T : ℝ) * deriv (fun t => F (l τ, t)) (4 * T * s)) := by
    intro τ s
    refine (hGd τ s).unique ?_
    have h1 := ((hFD (l τ) (4 * T * s)).scomp s (hlinD s)).const_mul (k τ : ℂ)
    exact h1
  have hG'0 : ∀ τ s, fderiv ℝ G (τ, s) (0, 1) ≠ 0 := by
    intro τ s
    rw [hG'e]
    refine mul_ne_zero (by exact_mod_cast (hk0 τ).ne') (mul_ne_zero ?_ (hFd _ _))
    exact_mod_cast (by positivity : (4 * T : ℝ) ≠ 0)
  have hGper : ∀ τ s, G (τ, s + 1) = G (τ, s) := fun τ s => by
    simp only [G]; rw [mul_add, mul_one, hFper]
  have hreg : ∀ τ s, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < D (t * (G (τ, s)).re) (t * (G (τ, s)).im) ∧
      0 < W (t * (G (τ, s)).re) (t * (G (τ, s)).im) := by
    intro τ s t ht
    rcases le_total τ (1 / 2) with h | h
    · have e1 : k τ = a := by
        simp only [k, σ]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
      have hn : ‖G (τ, s)‖ < δ := by
        simp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 τ).le, e1]
        exact (mul_le_mul_of_nonneg_left (hB _ (hlI τ) _) ha0.le).trans_lt haB
      have hb : ∀ x : ℝ, |x| ≤ ‖G (τ, s)‖ → |t * x| < δ := fun x hx => by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [ht.2, abs_nonneg x, mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg x)]
      have := hsmall _ _ (hb _ (Complex.abs_re_le_norm _)) (hb _ (Complex.abs_im_le_norm _))
      exact ⟨this.1, this.2.1⟩
    · have e1 : l τ = 0 := by
        simp only [l, σ]
        rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
      have e2 : (G (τ, s)).re = k τ * (Z (4 * T * s)).re ∧
          (G (τ, s)).im = k τ * (Z (4 * T * s)).im := by
        simp only [G, e1, hFZ]
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; exact ⟨rfl, rfl⟩
      rw [e2.1, e2.2, ← mul_assoc, ← mul_assoc]
      exact hray _ _ ⟨mul_nonneg ht.1 (hk0 τ).le, mul_le_one₀ ht.2 (hk0 τ).le (hk1 τ)⟩
  have hk00 : k 0 = a := by
    simp only [k, σ]; rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
  have hl00 : l 0 = 1 := by
    simp only [l, σ]; rw [mul_zero, Real.smoothTransition.zero]; ring
  have hcirc : ∀ s, G (0, s) = a * Complex.exp ((2 * Real.pi * s + Complex.arg u : ℝ) * Complex.I) := by
    intro s
    simp only [G]
    rw [hk00, hl00, hFu]
    have h1 : u = Complex.exp (Complex.arg u * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rw [hu, Complex.ofReal_one, one_mul] at this; exact this.symm
    conv_lhs => rw [h1]
    rw [← Complex.exp_add]; congr 2
    rw [show Real.pi * (4 * T * s) / (2 * T) = 2 * Real.pi * s by field_simp; ring]
    push_cast; ring
  have hnorm : ∀ s, ‖G (0, s)‖ < δ := fun s => by
    simp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 0).le, hk00]
    exact (mul_le_mul_of_nonneg_left (hB _ (hlI 0) _) ha0.le).trans_lt haB
  refine ⟨G, a, Complex.arg u, ha0, hGs, hGper, ?_, hG'0, hreg, ?_, hcirc, ?_⟩
  · intro τ s t h
    simp only [G] at h
    have h7 := mul_left_cancel₀ (by exact_mod_cast (hk0 τ).ne' : (k τ : ℂ) ≠ 0) h
    obtain ⟨n, hn⟩ := hFi _ _ _ h7
    refine ⟨n, mul_left_cancel₀ (by positivity : (4 * T : ℝ) ≠ 0) ?_⟩
    rw [hn]; ring
  · intro s
    have e1 : k 1 = 1 := by
      simp only [k, σ]; rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.smoothTransition.one]; ring
    have e2 : l 1 = 0 := by
      simp only [l, σ]; rw [Real.smoothTransition.one_of_one_le (by norm_num)]; ring
    simp only [G]; rw [e1, e2, hFZ, Complex.ofReal_one, one_mul]
  · intro s
    have h7 := (hsmall _ _ ((Complex.abs_re_le_norm _).trans_lt (hnorm s))
      ((Complex.abs_im_le_norm _).trans_lt (hnorm s))).2.2
    have h8 : (G (0, s)).re ^ 2 + (G (0, s)).im ^ 2 = a ^ 2 := by
      rw [hcirc, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s + Complex.arg u)
    rwa [h8] at h7

end T116O

open T116O

private theorem disk_and_linking_of_symmetric_orbit_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (γ : ℝ → Phase) (T : ℝ) (hT : 0 < T)
    (hmem : ∀ t, γ t ∈ leftEnergyComponent μ c)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t)) t)
    (hanti : ∀ t, γ (t + 2 * T) = -γ t) (hrefl : ∀ t, γ (-t) = -jacobiQ₂Reflection (γ t))
    (hz : ∀ t, ¬ (γ t 0 = 0 ∧ γ t 1 = 0))
    (hrest : ∀ t, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 1 = 0))
    (hmono : StrictMonoOn (fun t => γ t 0 ^ 2 - γ t 1 ^ 2) (Icc 0 T))
    (hlow : ∀ t ∈ Ioo 0 T, γ t 0 * γ t 1 < 0) (g : ℝ → HryniewiczCriterion.R4)
    (hg : ∀ s, g s = ![γ (4 * T * s) 2, γ (4 * T * s) 0, γ (4 * T * s) 3, γ (4 * T * s) 1]) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (g s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (g s))
        (fun s => HryniewiczCriterion.radialNormalize
          (g s + ε • HryniewiczCriterion.quatQ2 (g s))) (-1) := by
  set K := leviCivitaHamiltonian μ c with hK
  have hloc : ∀ s ∈ leftEnergyComponent μ c, K s = 0 ∧ 0 < secondCollisionDistanceSq s := fun s hs =>
    show s ∈ regularEnergyLocus μ c from connectedComponentIn_subset _ _ hs
  have hγs : ContDiff ℝ ∞ γ := traj_smooth _ γ hγ fun t => hvf_smooth μ c _ (hloc _ (hmem t)).2
  have hγi : ∀ i, ContDiff ℝ ∞ fun t => γ t i := fun i => (contDiff_apply ℝ ℝ i).comp hγs
  have hγd : ∀ i t, HasDerivAt (fun t => γ t i) (hamiltonianVectorField K (γ t) i) t := fun i t =>
    hasDerivAt_pi.1 (hγ t) i
  -- the complex position curve
  let Z : ℝ → ℂ := fun t => (γ t 0 : ℂ) + (γ t 1 : ℂ) * Complex.I
  have hZre : ∀ t, (Z t).re = γ t 0 := fun t => by simp [Z]
  have hZim : ∀ t, (Z t).im = γ t 1 := fun t => by simp [Z]
  have hZs : ContDiff ℝ ∞ Z := (Complex.ofRealCLM.contDiff.comp (hγi 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hγi 1)).mul contDiff_const)
  have hreD : ∀ {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun t => (f t).re) f'.re t := fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have himD : ∀ {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun t => (f t).im) f'.im t := fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hZd : ∀ t, (deriv Z t).re = hamiltonianVectorField K (γ t) 0 ∧
      (deriv Z t).im = hamiltonianVectorField K (γ t) 1 := by
    intro t
    have h1 := (hZs.differentiable (by simp) t).hasDerivAt
    constructor
    · have h2 := hreD h1; simp only [hZre] at h2; exact h2.unique (hγd 0 t)
    · have h2 := himD h1; simp only [hZim] at h2; exact h2.unique (hγd 1 t)
  have hZsq : ∀ t, (Z t ^ 2).re = γ t 0 ^ 2 - γ t 1 ^ 2 ∧ (Z t ^ 2).im = 2 * (γ t 0 * γ t 1) := by
    intro t; rw [sq, Complex.mul_re, Complex.mul_im, hZre, hZim]; constructor <;> ring
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ → ℝ, ∀ x y, D x y = (2 * (x ^ 2 - y ^ 2) - 1) ^ 2 + (4 * x * y) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → ℝ, ∀ x y, W x y = (2 * (x ^ 2 + y ^ 2) * y + μ * y) ^ 2 +
      (-(2 * (x ^ 2 + y ^ 2) * x) + μ * x) ^ 2 - 2 * c * (x ^ 2 + y ^ 2) + (1 - μ) +
      2 * μ * (x ^ 2 + y ^ 2) / Real.sqrt (D x y) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hray, hlift⟩ := left_component_velocity_fibre μ c hμ0 hμ1 hc D W hD hW
  have hDs : ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 p.2 := by simp only [hD]; fun_prop
  have hWs : ∀ p : ℝ × ℝ, 0 < D p.1 p.2 → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2) p := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (D p.1 p.2)) p :=
      hDs.contDiffAt.sqrt hp.ne'
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * (p.1 ^ 2 + p.2 ^ 2) * p.2 + μ * p.2) ^ 2 +
      (-(2 * (p.1 ^ 2 + p.2 ^ 2) * p.1) + μ * p.1) ^ 2 - 2 * c * (p.1 ^ 2 + p.2 ^ 2) + (1 - μ) := by
      fun_prop
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * μ * (p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have h4 : (fun p : ℝ × ℝ => W p.1 p.2) = _ := funext fun p => hW p.1 p.2
    rw [h4]
    exact h2.contDiffAt.add (h3.contDiffAt.div h1 (Real.sqrt_pos.2 hp).ne')
  obtain ⟨G, a, α, ha0, hGs, hGper, hGi, hG'0', hreg, hG1, hcirc, hWa⟩ :=
    family μ c hμ1 T hT D W hD hW Z hZs
      (fun t => by
        apply Complex.ext
        · rw [Complex.neg_re, hZre, hZre, hanti]; rfl
        · rw [Complex.neg_im, hZim, hZim, hanti]; rfl)
      (fun t => by
        apply Complex.ext
        · rw [Complex.neg_re, Complex.conj_re, hZre, hZre, hrefl]; simp [jacobiQ₂Reflection]
        · rw [Complex.neg_im, Complex.conj_im, hZim, hZim, hrefl]; simp [jacobiQ₂Reflection])
      (fun t h => hz t ⟨by rw [← hZre, h]; rfl, by rw [← hZim, h]; rfl⟩)
      (fun t h => hrest t ⟨by rw [← (hZd t).1, h]; rfl, by rw [← (hZd t).2, h]; rfl⟩)
      (by simpa only [(hZsq _).1] using hmono)
      (fun t ht => by rw [(hZsq t).2]; have := hlow t ht; linarith)
      (fun r t ht => by rw [hZre, hZim]; exact hray _ (hmem r) (hrest r) t ht)
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ × ℝ → ℂ, ∀ p, G' p = fderiv ℝ G p (0, 1) := ⟨_, fun _ => rfl⟩
  have hG's : ContDiff ℝ ∞ G' := by
    rw [show G' = _ from funext hG']; exact (hGs.fderiv_right (by simp)).clm_apply contDiff_const
  have hG'0 : ∀ τ s, G' (τ, s) ≠ 0 := fun τ s => by rw [hG']; exact hG'0' τ s
  have hGd : ∀ τ s, HasDerivAt (fun s => G (τ, s)) (G' (τ, s)) s := fun τ s => by
    rw [hG']
    exact (hGs.differentiable (by simp) (τ, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s τ).prodMk (hasDerivAt_id s))
  have hlinD : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 4 * T * s) (4 * T) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (4 * T)
  have hG'per : ∀ τ s, G' (τ, s + 1) = G' (τ, s) := fun τ s => by
    have h1 := (hGd τ (s + 1)).comp_add_const s 1
    simp only [hGper] at h1
    exact h1.unique (hGd τ s)
  -- the lifted loops
  obtain ⟨x, hx⟩ : ∃ x : ℝ × ℝ → ℝ, ∀ p, x p = (G p).re := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ × ℝ → ℝ, ∀ p, y p = (G p).im := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ × ℝ → ℝ, ∀ p, x' p = (G' p).re := ⟨_, fun _ => rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ℝ × ℝ → ℝ, ∀ p, y' p = (G' p).im := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ → ℝ, ∀ p, q p = Real.sqrt (x' p ^ 2 + y' p ^ 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ × ℝ → ℝ, ∀ p, R p = Real.sqrt (W (x p) (y p)) := ⟨_, fun _ => rfl⟩
  have hxd : ∀ τ s, HasDerivAt (fun s => x (τ, s)) (x' (τ, s)) s := fun τ s => by
    simp only [hx, hx']; exact hreD (hGd τ s)
  have hyd : ∀ τ s, HasDerivAt (fun s => y (τ, s)) (y' (τ, s)) s := fun τ s => by
    simp only [hy, hy']; exact himD (hGd τ s)
  have hregx : ∀ τ s, ∀ t ∈ Icc (0 : ℝ) 1, 0 < D (t * x (τ, s)) (t * y (τ, s)) ∧
      0 < W (t * x (τ, s)) (t * y (τ, s)) := fun τ s => by simp only [hx, hy]; exact hreg τ s
  have hreg1 : ∀ p : ℝ × ℝ, 0 < D (x p) (y p) ∧ 0 < W (x p) (y p) :=
    fun p => by simpa only [one_mul] using hregx p.1 p.2 1 ⟨zero_le_one, le_rfl⟩
  have gx : ContDiff ℝ ∞ x := by rw [show x = _ from funext hx]; exact Complex.reCLM.contDiff.comp hGs
  have gy : ContDiff ℝ ∞ y := by rw [show y = _ from funext hy]; exact Complex.imCLM.contDiff.comp hGs
  have gx' : ContDiff ℝ ∞ x' := by
    rw [show x' = _ from funext hx']; exact Complex.reCLM.contDiff.comp hG's
  have gy' : ContDiff ℝ ∞ y' := by
    rw [show y' = _ from funext hy']; exact Complex.imCLM.contDiff.comp hG's
  have hq2 : ∀ p, 0 < x' p ^ 2 + y' p ^ 2 := by
    intro p
    by_cases h : x' p = 0
    · have : y' p ≠ 0 := fun h' => hG'0 p.1 p.2 (Complex.ext (by rw [← hx']; exact h) (by rw [← hy']; exact h'))
      positivity
    · positivity
  have hq0 : ∀ p, 0 < q p := fun p => by rw [hq]; exact Real.sqrt_pos.2 (hq2 p)
  have gq : ContDiff ℝ ∞ q := by
    rw [show q = _ from funext hq]
    exact ((gx'.pow 2).add (gy'.pow 2)).sqrt fun p => (hq2 p).ne'
  have hR0 : ∀ p, 0 < R p := fun p => by rw [hR]; exact Real.sqrt_pos.2 (hreg1 p).2
  have gR : ContDiff ℝ ∞ R := by
    rw [show R = _ from funext hR]
    refine ContDiff.sqrt (contDiff_iff_contDiffAt.2 fun p => ?_) fun p => (hreg1 p).2.ne'
    exact ContDiffAt.comp p (g := fun p : ℝ × ℝ => W p.1 p.2) (f := fun p => (x p, y p))
      (hWs (x p, y p) (hreg1 p).1) (gx.prodMk gy).contDiffAt
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → ℝ → Phase, ∀ τ s, Γ τ s = ![x (τ, s), y (τ, s),
    2 * (x (τ, s) ^ 2 + y (τ, s) ^ 2) * y (τ, s) + μ * y (τ, s) + R (τ, s) * (x' (τ, s) / q (τ, s)),
    -(2 * (x (τ, s) ^ 2 + y (τ, s) ^ 2) * x (τ, s)) + μ * x (τ, s) + R (τ, s) * (y' (τ, s) / q (τ, s))] :=
    ⟨_, fun _ _ => rfl⟩
  have hΓc0 : ∀ τ s, Γ τ s 0 = x (τ, s) := fun τ s => by rw [hΓ]; rfl
  have hΓc1 : ∀ τ s, Γ τ s 1 = y (τ, s) := fun τ s => by rw [hΓ]; rfl
  have hΓc2 : ∀ τ s, Γ τ s 2 = 2 * (x (τ, s) ^ 2 + y (τ, s) ^ 2) * y (τ, s) + μ * y (τ, s) +
      R (τ, s) * (x' (τ, s) / q (τ, s)) := fun τ s => by rw [hΓ]; rfl
  have hΓc3 : ∀ τ s, Γ τ s 3 = -(2 * (x (τ, s) ^ 2 + y (τ, s) ^ 2) * x (τ, s)) + μ * x (τ, s) +
      R (τ, s) * (y' (τ, s) / q (τ, s)) := fun τ s => by rw [hΓ]; rfl
  have hΓs : ContDiff ℝ ∞ (Function.uncurry Γ) := by
    rw [show Function.uncurry Γ = _ from funext fun p => hΓ p.1 p.2]
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact gx
    · exact gy
    · exact (((contDiff_const.mul ((gx.pow 2).add (gy.pow 2))).mul gy).add (contDiff_const.mul gy)).add
        (gR.mul (gx'.div gq fun p => (hq0 p).ne'))
    · exact (((contDiff_const.mul ((gx.pow 2).add (gy.pow 2))).mul gx).neg.add
        (contDiff_const.mul gx)).add (gR.mul (gy'.div gq fun p => (hq0 p).ne'))
  have hΓm : ∀ τ s, Γ τ s ∈ leftEnergyComponent μ c := by
    intro τ s
    rw [hΓ, hR]
    refine hlift (x (τ, s)) (y (τ, s)) (x' (τ, s) / q (τ, s)) (y' (τ, s) / q (τ, s)) ?_ (hregx τ s)
    have h1 : q (τ, s) ^ 2 = x' (τ, s) ^ 2 + y' (τ, s) ^ 2 := by
      rw [hq]; exact Real.sq_sqrt (hq2 _).le
    rw [div_pow, div_pow, ← add_div, ← h1, div_self (pow_ne_zero 2 (hq0 _).ne')]
  have hv : ∀ τ s, hamiltonianVectorField K (Γ τ s) 0 = R (τ, s) * (x' (τ, s) / q (τ, s)) ∧
      hamiltonianVectorField K (Γ τ s) 1 = R (τ, s) * (y' (τ, s) / q (τ, s)) := by
    intro τ s
    obtain ⟨h1, h2⟩ := leviCivita_position_velocity μ c (Γ τ s) (hloc _ (hΓm τ s)).2
    rw [h1, h2, hΓc0, hΓc1, hΓc2, hΓc3]
    constructor <;> ring
  have hΓp : ∀ τ s, Γ τ (s + 1) = Γ τ s := fun τ s => by
    simp only [hΓ, hx, hy, hx', hy', hq, hR, hGper, hG'per]
  have hΓd : ∀ τ s, HasDerivAt (Γ τ) (deriv (Γ τ) s) s := fun τ s =>
    ((hΓs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => (τ, s))).differentiable
      (by simp) s).hasDerivAt
  have hΓ0 : ∀ τ s, deriv (Γ τ) s 0 = x' (τ, s) := fun τ s =>
    by
    have h := hasDerivAt_pi.1 (hΓd τ s) 0
    simp only [hΓc0] at h; exact h.unique (hxd τ s)
  have hΓ1 : ∀ τ s, deriv (Γ τ) s 1 = y' (τ, s) := fun τ s =>
    by
    have h := hasDerivAt_pi.1 (hΓd τ s) 1
    simp only [hΓc1] at h; exact h.unique (hyd τ s)
  obtain ⟨j, hj⟩ : ∃ j : Phase → HryniewiczCriterion.R4, ∀ s, j s = ![s 2, s 0, s 3, s 1] :=
    ⟨_, fun _ => rfl⟩
  have hjd : ∀ {f : ℝ → Phase} {f' : Phase} {t : ℝ}, HasDerivAt f f' t →
      HasDerivAt (fun t => j (f t)) (j f') t := by
    intro f f' t h
    have h' := hasDerivAt_pi.1 h
    simp only [hj]
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h' 2
    · exact h' 0
    · exact h' 3
    · exact h' 1
  -- the last loop is the orbit
  have hend : ∀ s, Γ 1 s = γ (4 * T * s) := by
    intro s
    have hx1 : ∀ s, x (1, s) = γ (4 * T * s) 0 := fun s => by rw [hx, hG1, hZre]
    have hy1 : ∀ s, y (1, s) = γ (4 * T * s) 1 := fun s => by rw [hy, hG1, hZim]
    obtain ⟨v0, v1⟩ := leviCivita_position_velocity μ c (γ (4 * T * s)) (hloc _ (hmem _)).2
    have hx1' : x' (1, s) = 4 * T * hamiltonianVectorField K (γ (4 * T * s)) 0 := by
      have h1 := hxd 1 s
      simp only [hx1] at h1
      exact h1.unique ((hγd 0 (4 * T * s)).scomp s (hlinD s))
    have hy1' : y' (1, s) = 4 * T * hamiltonianVectorField K (γ (4 * T * s)) 1 := by
      have h1 := hyd 1 s
      simp only [hy1] at h1
      exact h1.unique ((hγd 1 (4 * T * s)).scomp s (hlinD s))
    have hx1 := hx1 s
    have hy1 := hy1 s
    set S := γ (4 * T * s) with hS
    have hWv : W (S 0) (S 1) = hamiltonianVectorField K S 0 ^ 2 + hamiltonianVectorField K S 1 ^ 2 := by
      have h1 : K S = 0 := (hloc _ (hmem _)).1
      have e : secondCollisionDistanceSq S = D (S 0) (S 1) := by rw [hD]; rfl
      simp only [hK, leviCivitaHamiltonian, wNormSq, zNormSq, e] at h1
      rw [v0, v1]
      rw [hW]
      linear_combination (-2 : ℝ) * h1
    have hqR : q (1, s) = 4 * T * R (1, s) := by
      rw [hq, hR, hx1, hy1, hWv, hx1', hy1', show (4 * T * hamiltonianVectorField K S 0) ^ 2 +
        (4 * T * hamiltonianVectorField K S 1) ^ 2 = (4 * T) ^ 2 * (hamiltonianVectorField K S 0 ^ 2 +
          hamiltonianVectorField K S 1 ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    have hRn := (hR0 (1, s)).ne'
    have f0 : R (1, s) * (x' (1, s) / q (1, s)) = hamiltonianVectorField K S 0 := by
      rw [hqR, hx1']; field_simp
    have f1 : R (1, s) * (y' (1, s) / q (1, s)) = hamiltonianVectorField K S 1 := by
      rw [hqR, hy1']; field_simp
    ext i; fin_cases i
    · exact (hΓc0 1 s).trans hx1
    · exact (hΓc1 1 s).trans hy1
    · refine (hΓc2 1 s).trans ?_
      rw [f0, hx1, hy1, v0]; show _ = S 2; ring
    · refine (hΓc3 1 s).trans ?_
      rw [f1, hx1, hy1, v1]; show _ = S 3; ring
  have hgj : (fun s => j (Γ 1 s)) = g := funext fun s => by rw [hend, hg, hj]
  -- the first loop lies over a round circle
  have hx0 : ∀ s, x (0, s) = a * Real.cos (2 * Real.pi * s + α) := fun s => by
    rw [hx, hcirc, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hy0 : ∀ s, y (0, s) = a * Real.sin (2 * Real.pi * s + α) := fun s => by
    rw [hy, hcirc, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hlinA : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.pi * s + α) (2 * Real.pi) s :=
    fun s => by simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).add_const (α)
  have hx0' : ∀ s, x' (0, s) = -(2 * Real.pi) * y (0, s) := fun s => by
    have h1 : HasDerivAt (fun s => x (0, s)) (x' (0, s)) s := hxd 0 s
    simp only [hx0] at h1
    rw [h1.unique ((hlinA s).cos.const_mul a), hy0]; ring
  have hy0' : ∀ s, y' (0, s) = 2 * Real.pi * x (0, s) := fun s => by
    have h1 : HasDerivAt (fun s => y (0, s)) (y' (0, s)) s := hyd 0 s
    simp only [hy0] at h1
    rw [h1.unique ((hlinA s).sin.const_mul a), hx0]; ring
  have hr2 : ∀ s, x (0, s) ^ 2 + y (0, s) ^ 2 = a ^ 2 := fun s => by
    rw [hx0, hy0]
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s + α)
  have hpi := Real.pi_pos
  have hstart : ∀ s, 0 < HryniewiczCriterion.liouvilleForm (j (Γ 0 s))
      (deriv (fun s => j (Γ 0 s)) s) := by
    intro s
    rw [(hjd (hΓd 0 s)).deriv]
    set d := deriv (Γ 0) s with hd
    have hq0' : q (0, s) = 2 * Real.pi * a := by
      rw [hq, hx0', hy0', show (-(2 * Real.pi) * y (0, s)) ^ 2 + (2 * Real.pi * x (0, s)) ^ 2 =
        (2 * Real.pi * a) ^ 2 by rw [mul_pow _ a, ← hr2 s]; ring, Real.sqrt_sq (by positivity)]
    -- position times momentum
    have hpr : ∀ s, x (0, s) * Γ 0 s 2 + y (0, s) * Γ 0 s 3 = 2 * μ * (x (0, s) * y (0, s)) := by
      intro s
      rw [hΓc2, hΓc3, hx0', hy0']; ring
    have h1 := hasDerivAt_pi.1 (hΓd 0 s)
    have hdx : HasDerivAt (fun s => x (0, s)) (x' (0, s)) s := hxd 0 s
    have hdy : HasDerivAt (fun s => y (0, s)) (y' (0, s)) s := hyd 0 s
    have h2 := (hdx.mul (h1 2)).add (hdy.mul (h1 3))
    have h3 := (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (hpr s).symm)).unique
      ((hdx.mul hdy).const_mul (2 * μ))
    have h4 : x' (0, s) * Γ 0 s 2 + x (0, s) * d 2 + (y' (0, s) * Γ 0 s 3 + y (0, s) * d 3) =
      2 * μ * (x' (0, s) * y (0, s) + x (0, s) * y' (0, s)) := h3
    have hw2 : Γ 0 s 2 = 2 * (x (0, s) ^ 2 + y (0, s) ^ 2) * y (0, s) + μ * y (0, s) +
        R (0, s) * (-y (0, s) / a) := by
      rw [hΓc2]
      rw [hx0', hq0']; congr 2; field_simp
    have hw3 : Γ 0 s 3 = -(2 * (x (0, s) ^ 2 + y (0, s) ^ 2) * x (0, s)) + μ * x (0, s) +
        R (0, s) * (x (0, s) / a) := by
      rw [hΓc3]
      rw [hy0', hq0']; congr 2; field_simp
    have hd0 : d 0 = x' (0, s) := hΓ0 0 s
    have hd1 : d 1 = y' (0, s) := hΓ1 0 s
    have hval : HryniewiczCriterion.liouvilleForm (j (Γ 0 s)) (j d) =
        2 * Real.pi * a * (R (0, s) - 2 * a ^ 3) := by
      have e1 : HryniewiczCriterion.liouvilleForm (j (Γ 0 s)) (j d) =
          (Γ 0 s 2 * d 0 - x (0, s) * d 2 + Γ 0 s 3 * d 1 - y (0, s) * d 3) / 2 := by
        rw [hj, hj, ← hΓc0, ← hΓc1]; rfl
      have e2 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
      have e3 : HryniewiczCriterion.liouvilleForm (j (Γ 0 s)) (j d) =
          Γ 0 s 2 * x' (0, s) + Γ 0 s 3 * y' (0, s) -
            μ * (x' (0, s) * y (0, s) + x (0, s) * y' (0, s)) := by
        rw [e1, hd0, hd1]; linear_combination (-1 / 2 : ℝ) * h4
      rw [e3, hw2, hw3, hx0', hy0']
      have e4 := hr2 s
      rw [e4, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (2 * Real.pi * R (0, s) * a⁻¹ - 4 * Real.pi * a ^ 2) * e4 +
        2 * Real.pi * R (0, s) * a * e2
    rw [hval]
    have hRa : 2 * a ^ 3 < R (0, s) := by
      rw [hR, hx, hy]
      refine Real.lt_sqrt_of_sq_lt ?_
      calc (2 * a ^ 3) ^ 2 = 4 * (a ^ 2) ^ 3 := by ring
        _ < _ := hWa s
    exact mul_pos (by positivity) (by linarith)
  obtain ⟨hdisk, hlink⟩ := HryniewiczCriterion.disk_and_linking_of_loop_over_circle a (α) ha0
    (fun s => Γ 0 s 2) (fun s => Γ 0 s 3)
    ((contDiff_apply ℝ ℝ (2 : Fin 4)).comp (hΓs.comp (contDiff_const.prodMk contDiff_id)))
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).comp (hΓs.comp (contDiff_const.prodMk contDiff_id)))
    (fun s => by simp only [hΓp]) (fun s => by simp only [hΓp]) (fun s => j (Γ 0 s))
    (fun s => by
      rw [← hx0, ← hy0, hj, hΓc0, hΓc1]) hstart
  have hfin := disk_and_linking_of_position_isotopy μ c hμ0 hμ1 hc (-1) Γ hΓs hΓp hΓm
    (fun τ s t h0 h1 => hGi τ s t (Complex.ext
      (by rw [hΓc0, hΓc0, hx, hx] at h0; exact h0) (by rw [hΓc1, hΓc1, hy, hy] at h1; exact h1)))
    (fun τ s h => by
      rw [← hK, (hv τ s).1, (hv τ s).2] at h
      have hRn := (hR0 (τ, s)).ne'
      have hqn := (hq0 (τ, s)).ne'
      have h1 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h.1).resolve_left hRn)).resolve_right hqn
      have h2 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h.2).resolve_left hRn)).resolve_right hqn
      exact hG'0 τ s (Complex.ext (by rw [← hx']; exact h1) (by rw [← hy']; exact h2)))
    (fun τ s => by
      have hRn := (hR0 (τ, s)).ne'
      have hqn := (hq0 (τ, s)).ne'
      refine ⟨q (τ, s) / R (τ, s), div_pos (hq0 _) (hR0 _), ?_, ?_⟩
      · rw [← hK, (hv τ s).1, hΓ0]; field_simp
      · rw [← hK, (hv τ s).2, hΓ1]; field_simp)
    (fun τ s => j (Γ τ s)) (fun τ s => hj _) hstart
    (fun s => by
      have h1 : (fun s => j (Γ 1 s)) = fun s => j (γ (4 * T * s)) := funext fun s => by rw [hend]
      have h2 := hjd ((hγ (4 * T * s)).scomp s (hlinD s))
      show 0 < HryniewiczCriterion.liouvilleForm (j (Γ 1 s)) (deriv (fun s => j (Γ 1 s)) s)
      rw [h1, show deriv (fun s => j (γ (4 * T * s))) s = _ from h2.deriv, hend]
      set S := γ (4 * T * s) with hS
      have h3 := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc S (hmem _)
      rw [T116O.fderiv_eq] at h3
      have h4 : HryniewiczCriterion.liouvilleForm (j S) (j ((4 * T) • hamiltonianVectorField K S)) =
          2 * T * (-S 0 * hamiltonianVectorField K S 2 - S 1 * hamiltonianVectorField K S 3 +
            S 2 * hamiltonianVectorField K S 0 + S 3 * hamiltonianVectorField K S 1) := by
        rw [hj, hj]
        show (S 2 * (4 * T * hamiltonianVectorField K S 0) - S 0 * (4 * T * hamiltonianVectorField K S 2) +
          S 3 * (4 * T * hamiltonianVectorField K S 1) -
          S 1 * (4 * T * hamiltonianVectorField K S 3)) / 2 = _
        ring
      rw [h4]; exact mul_pos (by positivity) h3)
    hdisk hlink
  have hgj' : ∀ s, j (Γ 1 s) = g s := fun s => congrFun hgj s
  simpa only [hgj'] using hfin

end BirkhoffGlobalSection

open BirkhoffGlobalSection

open Set

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (γ : ℝ → Phase) (T : ℝ) (hT : 0 < T)
    (hmem : ∀ t, γ t ∈ leftEnergyComponent μ c)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t)) t)
    (hanti : ∀ t, γ (t + 2 * T) = -γ t) (hrefl : ∀ t, γ (-t) = -jacobiQ₂Reflection (γ t))
    (hz : ∀ t, ¬ (γ t 0 = 0 ∧ γ t 1 = 0))
    (hrest : ∀ t, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 1 = 0))
    (hmono : StrictMonoOn (fun t => γ t 0 ^ 2 - γ t 1 ^ 2) (Icc 0 T))
    (hlow : ∀ t ∈ Ioo 0 T, γ t 0 * γ t 1 < 0) (g : ℝ → HryniewiczCriterion.R4)
    (hg : ∀ s, g s = ![γ (4 * T * s) 2, γ (4 * T * s) 0, γ (4 * T * s) 3, γ (4 * T * s) 1]) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (g s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (g s))
        (fun s => HryniewiczCriterion.radialNormalize
          (g s + ε • HryniewiczCriterion.quatQ2 (g s))) (-1) :=
  disk_and_linking_of_symmetric_orbit_aux μ c hμ0 hμ1 hc γ T hT hmem hγ hanti hrefl hz hrest hmono hlow g hg

end

namespace BirkhoffGlobalSection

open Set

/-- Knot type of a symmetric retrograde orbit. Let `γ` be a trajectory of the regularized field on the
selected component with `γ (t + 2 T) = -γ t` and `γ (-t) = -ρ (γ t)`, where `ρ` is the reflection, and
suppose that its position never vanishes and never rests. Suppose also that on `[0, T]` the physical
position `2 z²` moves strictly to the right, and that it lies strictly below the axis on `(0, T)`. In the
coordinates `(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`, the radial projection of the closed loop
`s ↦ γ (4 T s)` bounds a smoothly embedded closed disk in the unit sphere, and the loop has linking number
`-1` with its small push-offs along `Q₂`. -/
theorem disk_and_linking_of_symmetric_orbit (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (γ : ℝ → Phase) (T : ℝ) (hT : 0 < T)
    (hmem : ∀ t, γ t ∈ leftEnergyComponent μ c)
    (hγ : ∀ t, HasDerivAt γ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t)) t)
    (hanti : ∀ t, γ (t + 2 * T) = -γ t) (hrefl : ∀ t, γ (-t) = -jacobiQ₂Reflection (γ t))
    (hz : ∀ t, ¬ (γ t 0 = 0 ∧ γ t 1 = 0))
    (hrest : ∀ t, ¬ (hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 0 = 0 ∧
      hamiltonianVectorField (leviCivitaHamiltonian μ c) (γ t) 1 = 0))
    (hmono : StrictMonoOn (fun t => γ t 0 ^ 2 - γ t 1 ^ 2) (Icc 0 T))
    (hlow : ∀ t ∈ Ioo 0 T, γ t 0 * γ t 1 < 0) (g : ℝ → HryniewiczCriterion.R4)
    (hg : ∀ s, g s = ![γ (4 * T * s) 2, γ (4 * T * s) 0, γ (4 * T * s) 3, γ (4 * T * s) 1]) :
    (∃ e : Plane → HryniewiczCriterion.R4, HryniewiczCriterion.IsSmoothDiskEmbedding e ∧
      (∀ u, HryniewiczCriterion.euclidNorm (e u) = 1) ∧
      e '' HryniewiczCriterion.unitCircle = range fun s => HryniewiczCriterion.radialNormalize (g s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      HryniewiczCriterion.IsLinkingNumber (fun s => HryniewiczCriterion.radialNormalize (g s))
        (fun s => HryniewiczCriterion.radialNormalize
          (g s + ε • HryniewiczCriterion.quatQ2 (g s))) (-1) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc γ T hT hmem hγ hanti hrefl hz hrest hmono hlow g hg
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
