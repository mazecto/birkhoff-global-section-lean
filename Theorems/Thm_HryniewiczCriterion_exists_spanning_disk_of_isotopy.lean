import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_SmoothLoop_exists_contDiff_circle_family
import Theorems.Thm_SmoothJetExtension_moving_circle_first_jet_extension
import Theorems.Thm_FlowCalculus_exists_continuous_bijective_complete_flow
import Theorems.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective

section




namespace HryniewiczCriterion

open Set Filter Topology Function
open scoped ContDiff

namespace T116I

private abbrev P2 := Fin 2 → ℝ

/-- Extension of a smooth function on a family of embedded circles. -/
private theorem extend (k : ℝ × P2 → R4) (hk : ContDiff ℝ ∞ k)
    (hinj : InjOn ((fun p : ℝ × P2 => (p.1, k p))) (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle))
    (hreg : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle),
      fderiv ℝ k p (0, BirkhoffGlobalSection.circleTangent p.2) ≠ 0)
    (h : ℝ × P2 → ℝ) (hh : ContDiff ℝ ∞ h) :
    ∃ H : ℝ × R4 → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle), H (p.1, k p) = h p := by
  have hT : ContDiff ℝ ∞ fun p : ℝ × P2 => ((0 : ℝ), BirkhoffGlobalSection.circleTangent p.2) := by
    refine contDiff_const.prodMk (contDiff_pi.2 fun i => ?_)
    fin_cases i
    · exact ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).neg
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd
  have hc1 : ContDiff ℝ ∞ fun _ : ℝ × P2 => ((1 : ℝ), (0 : P2)) := contDiff_const
  let a : ℝ × P2 → R4 := fun p => fderiv ℝ k p (1, 0)
  let b : ℝ × P2 → R4 := fun p => fderiv ℝ k p (0, BirkhoffGlobalSection.circleTangent p.2)
  let c : ℝ × P2 → ℝ := fun p => fderiv ℝ h p (1, 0)
  let d : ℝ × P2 → ℝ := fun p => fderiv ℝ h p (0, BirkhoffGlobalSection.circleTangent p.2)
  have hkd : ContDiff ℝ ∞ (fderiv ℝ k) := hk.fderiv_right (by simp)
  have hhd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have ha : ContDiff ℝ ∞ a := hkd.clm_apply hc1
  have hb : ContDiff ℝ ∞ b := hkd.clm_apply hT
  have hc : ContDiff ℝ ∞ c := hhd.clm_apply hc1
  have hd : ContDiff ℝ ∞ d := hhd.clm_apply hT
  have hai : ∀ i, ContDiff ℝ ∞ fun p => a p i := fun i => (contDiff_apply ℝ ℝ i).comp ha
  have hbi : ∀ i, ContDiff ℝ ∞ fun p => b p i := fun i => (contDiff_apply ℝ ℝ i).comp hb
  let N : ℝ × P2 → ℝ := fun p => ∑ i, b p i * b p i
  let M : ℝ × P2 → ℝ := fun p => ∑ i, a p i * b p i
  have hN : ContDiff ℝ ∞ N := ContDiff.sum fun i _ => (hbi i).mul (hbi i)
  have hM : ContDiff ℝ ∞ M := ContDiff.sum fun i _ => (hai i).mul (hbi i)
  have hN0 : ∀ p, b p ≠ 0 → N p ≠ 0 := by
    intro p hp h0
    apply hp; ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (b p i)).1 h0 i
      (Finset.mem_univ i)
    simpa using this
  let L : ℝ × P2 → ((ℝ × R4) →L[ℝ] ℝ) := fun p =>
    (c p - M p * (d p / N p)) • ContinuousLinearMap.fst ℝ ℝ R4 +
      ∑ i, (d p / N p * b p i) • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ R4))
  have hLa : ∀ p (x : ℝ) (v : R4), L p (x, v) = (c p - M p * (d p / N p)) * x +
      d p / N p * ∑ i, b p i * v i := by
    intro p x v
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  have hLs : ContDiffOn ℝ ∞ L {p | b p ≠ 0} := by
    have hdN : ContDiffOn ℝ ∞ (fun p => d p / N p) {p | b p ≠ 0} :=
      hd.contDiffOn.div hN.contDiffOn fun p hp => hN0 p hp
    refine ((hc.contDiffOn.sub (hM.contDiffOn.mul hdN)).smul contDiffOn_const).add
      (ContDiffOn.sum fun i _ => (hdN.mul (hbi i).contDiffOn).smul contDiffOn_const)
  have hLc : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle), ∀ x y : ℝ,
      fderiv ℝ h p (x, y • BirkhoffGlobalSection.circleTangent p.2) =
        L p (x, fderiv ℝ k p (x, y • BirkhoffGlobalSection.circleTangent p.2)) := by
    intro p hp x y
    have e : ((x, y • BirkhoffGlobalSection.circleTangent p.2) : ℝ × P2) =
        x • ((1 : ℝ), (0 : P2)) + y • ((0 : ℝ), BirkhoffGlobalSection.circleTangent p.2) := by
      ext <;> simp
    rw [hLa, e, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    show x * c p + y * d p = (c p - M p * (d p / N p)) * x + d p / N p * ∑ i, b p i * (x • a p + y • b p) i
    have e2 : ∑ i, b p i * (x • a p + y • b p) i = x * M p + y * N p := by
      simp only [M, N, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e2]
    have := hN0 p (hreg p hp)
    field_simp
    try ring
  obtain ⟨H, hH, hHc, hHe⟩ := SmoothJetExtension.moving_circle_first_jet_extension k hk hinj hreg h hh L
    {p | b p ≠ 0} (isOpen_ne.preimage hb.continuous) hreg hLs hLc
  exact ⟨H, hH, hHc, fun p hp => (hHe p hp).1⟩

private theorem dot_smul (c : ℝ) (x : R4) : dot4 (c • x) (c • x) = c ^ 2 * dot4 x x := by
  simp only [dot4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_pos {x : R4} (hx : x ≠ 0) : 0 < dot4 x x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hx ?_
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).1 h.symm i
    (Finset.mem_univ i)
  simpa using this

private theorem norm_eq_one {x : R4} : euclidNorm x = 1 ↔ dot4 x x = 1 := by
  rw [euclidNorm, Real.sqrt_eq_one]

private theorem rn_dot {x : R4} (hx : x ≠ 0) : dot4 (radialNormalize x) (radialNormalize x) = 1 := by
  rw [radialNormalize, dot_smul, euclidNorm, inv_pow, Real.sq_sqrt (dot_pos hx).le,
    inv_mul_cancel₀ (dot_pos hx).ne']

end T116I

open T116I

private theorem exists_spanning_disk_of_isotopy_aux (Γ : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s])
    (e₀ : Plane → R4) (he₀ : IsSmoothDiskEmbedding e₀) (hs₀ : ∀ u, euclidNorm (e₀ u) = 1)
    (hb₀ : e₀ '' unitCircle = range fun s => radialNormalize (Γ 0 s)) :
    ∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (Γ 1 s) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ τ, σ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hne : ∀ τ s, Γ (σ τ) s ≠ 0 := fun τ s => (hli _ (hσ τ) s).ne_zero 0
  let f : ℝ × ℝ → R4 := fun p => radialNormalize (Γ (σ p.1) p.2)
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ (σ p.1) p.2 :=
    hΓ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => (euclidNorm (Γ (σ p.1) p.2))⁻¹ := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => dot4 (Γ (σ p.1) p.2) (Γ (σ p.1) p.2) :=
      ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp hg).mul ((contDiff_apply ℝ ℝ i).comp hg)
    exact (h1.sqrt fun p => (dot_pos (hne _ _)).ne').inv fun p =>
      (Real.sqrt_pos.2 (dot_pos (hne _ _))).ne'
  have hf : ContDiff ℝ ∞ f := hE.smul hg
  obtain ⟨k, hk, hkf⟩ := SmoothLoop.exists_contDiff_circle_family f hf
    (fun τ t => by simp only [f, hper])
  let cir : ℝ → P2 := fun t => ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]
  have hcs : ∀ u ∈ BirkhoffGlobalSection.unitCircle, ∃ t, cir t = u := by
    intro u hu
    have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
    have hn : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show u 0 * u 0 + u 1 * u 1 = 1 by linarith,
        Real.sqrt_one]
    refine ⟨Complex.arg ⟨u 0, u 1⟩ / (2 * Real.pi), ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have e : 2 * Real.pi * (Complex.arg ⟨u 0, u 1⟩ / (2 * Real.pi)) = Complex.arg ⟨u 0, u 1⟩ := by
      field_simp
    have h1 := Complex.norm_mul_cos_arg (⟨u 0, u 1⟩ : ℂ)
    have h2 := Complex.norm_mul_sin_arg (⟨u 0, u 1⟩ : ℂ)
    rw [hn, one_mul] at h1 h2
    ext i; fin_cases i
    · show Real.cos _ = _
      rw [e, h1]; rfl
    · show Real.sin _ = _
      rw [e, h2]; rfl
  have hcc : ∀ t, cir t ∈ BirkhoffGlobalSection.unitCircle := fun t => by
    show cir t 0 ^ 2 + cir t 1 ^ 2 = 1
    simp [cir]
  have hcd : ∀ t, HasDerivAt cir ((2 * Real.pi) • BirkhoffGlobalSection.circleTangent (cir t)) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine hl.cos.congr_deriv ?_
      simp [BirkhoffGlobalSection.circleTangent, cir]; ring
    · refine hl.sin.congr_deriv ?_
      simp [BirkhoffGlobalSection.circleTangent, cir]; ring
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  -- embedded
  have hkinj : InjOn (fun p : ℝ × P2 => (p.1, k p)) (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle) := by
    rintro ⟨τ, u⟩ ⟨-, hu⟩ ⟨τ', v⟩ ⟨-, hv⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    obtain ⟨s, rfl⟩ := hcs u hu
    obtain ⟨t, rfl⟩ := hcs v hv
    have h3 : f (τ, s) = f (τ, t) := by rw [← hkf, ← hkf]; exact h2
    have ps : 0 < euclidNorm (Γ (σ τ) s) := Real.sqrt_pos.2 (dot_pos (hne τ s))
    have pt : 0 < euclidNorm (Γ (σ τ) t) := Real.sqrt_pos.2 (dot_pos (hne τ t))
    obtain ⟨n, hn⟩ := hinj _ (hσ τ) s t (euclidNorm (Γ (σ τ) s) * (euclidNorm (Γ (σ τ) t))⁻¹)
      (mul_pos ps (inv_pos.2 pt)) (by
        have h4 : (euclidNorm (Γ (σ τ) s))⁻¹ • Γ (σ τ) s = (euclidNorm (Γ (σ τ) t))⁻¹ • Γ (σ τ) t := h3
        rw [mul_smul, ← h4, smul_smul, mul_inv_cancel₀ (ne_of_gt ps), one_smul])
    have h5 : ∀ g : ℝ → ℝ, Function.Periodic g (2 * Real.pi) →
        g (2 * Real.pi * s) = g (2 * Real.pi * t) := by
      intro g hgp
      have := hgp.int_mul n (2 * Real.pi * t)
      rw [← this, hn]; congr 1; ring
    have : cir s = cir t := by
      simp only [cir, h5 _ Real.cos_periodic, h5 _ Real.sin_periodic]
    rw [this]
  -- immersed
  have hkreg : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle),
      fderiv ℝ k p (0, BirkhoffGlobalSection.circleTangent p.2) ≠ 0 := by
    rintro ⟨τ, u⟩ ⟨-, hu⟩ h0
    obtain ⟨s, rfl⟩ := hcs u hu
    have h1 : HasDerivAt (fun t => k (τ, cir t)) (fderiv ℝ k (τ, cir s)
        (0, (2 * Real.pi) • BirkhoffGlobalSection.circleTangent (cir s))) s :=
      (hk.differentiable (by simp) (τ, cir s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s τ).prodMk (hcd s))
    have h2 : ((0 : ℝ), (2 * Real.pi) • BirkhoffGlobalSection.circleTangent (cir s)) =
        (2 * Real.pi) • ((0 : ℝ), BirkhoffGlobalSection.circleTangent (cir s)) := by ext <;> simp
    rw [h2, map_smul, h0, smul_zero] at h1
    have h3 : (fun t => k (τ, cir t)) = fun t => (euclidNorm (Γ (σ τ) t))⁻¹ • Γ (σ τ) t :=
      funext fun t => hkf τ t
    rw [h3] at h1
    have hE1 : DifferentiableAt ℝ (fun t => (euclidNorm (Γ (σ τ) t))⁻¹) s :=
      (hE.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (τ, t))).differentiable
        (by simp) s
    have hG1 : DifferentiableAt ℝ (Γ (σ τ)) s :=
      (hg.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (τ, t))).differentiable
        (by simp) s
    have h4 := (hE1.hasDerivAt.smul hG1.hasDerivAt).unique h1
    have h5 := LinearIndependent.pair_iff.1 (hli _ (hσ τ) s) _ _ (by rw [add_comm]; exact h4)
    exact (inv_pos.2 (Real.sqrt_pos.2 (dot_pos (hne τ s)))).ne' h5.2
  -- the vector field
  have hkd : ContDiff ℝ ∞ fun p : ℝ × P2 => fderiv ℝ k p (1, 0) :=
    (hk.fderiv_right (by simp)).clm_apply contDiff_const
  choose V hV hVc hVe using fun i : Fin 4 => extend k hk hkinj hkreg
    (fun p => fderiv ℝ k p (1, 0) i) ((contDiff_apply ℝ ℝ i).comp hkd)
  let W : ℝ → R4 → R4 := fun τ x i => V i (τ, x) - (∑ j, V j (τ, x) * x j) * x i
  have hW : ContDiff ℝ ∞ fun p : ℝ × R4 => W p.1 p.2 := by
    refine contDiff_pi.2 fun i => ?_
    have hx : ∀ j, ContDiff ℝ ∞ fun p : ℝ × R4 => p.2 j := fun j =>
      (contDiff_apply ℝ ℝ j).comp contDiff_snd
    exact (hV i).sub ((ContDiff.sum fun j _ => (hV j).mul (hx j)).mul (hx i))
  have hWs : ∃ K : Set R4, IsCompact K ∧ ∀ t y, y ∉ K → W t y = 0 := by
    refine ⟨⋃ i, Prod.snd '' tsupport (V i), isCompact_iUnion fun i =>
      (hVc i).isCompact.image continuous_snd, fun t y hy => ?_⟩
    have h0 : ∀ i, V i (t, y) = 0 := fun i => by
      by_contra h
      exact hy (mem_iUnion.2 ⟨i, (t, y), subset_tsupport _ h, rfl⟩)
    ext i; simp [W, h0]
  obtain ⟨ψ, hψc, hψt, hψ0, hψb, hψd⟩ := FlowCalculus.exists_continuous_bijective_complete_flow W hW hWs
  have hψs := FlowCalculus.contDiff_complete_solution_family W ψ hW hψc hψ0 hψd
  have hψi := FlowCalculus.smooth_flow_spatial_derivative_injective W ψ hW hψs hψ0 hψd
  obtain ⟨-, huniq⟩ : True ∧ ∀ (x : R4) (γ : ℝ → R4), γ 0 = x →
      ContinuousOn γ (Icc 0 1) → (∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt γ (W t (γ t)) t) → γ 1 = ψ 1 x := by
    refine ⟨trivial, fun x γ h0 hc hd => ?_⟩
    obtain ⟨C, hC⟩ := FlowCalculus.uniform_spatial_lipschitz_of_compact_support W hW hWs 0 1
    have := ODE_solution_unique_of_mem_Icc_right (v := W) (s := fun _ => univ) (K := C) (f := γ)
      (g := fun t => ψ t x) (a := 0) (b := 1)
      (fun t ht => (hC t (Ico_subset_Icc_self ht)).lipschitzOnWith) hc
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => mem_univ _)
      ((hψt x).continuous.continuousOn) (fun t ht => (hψd t x).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (by simp [h0, hψ0])
    exact this ⟨zero_le_one, le_rfl⟩
  -- the flow carries the knots
  have hknot : ∀ s, ψ 1 (radialNormalize (Γ 0 s)) = radialNormalize (Γ 1 s) := by
    intro s
    have hd1 : ∀ τ, HasDerivAt (fun τ => k (τ, cir s)) (fderiv ℝ k (τ, cir s) (1, 0)) τ := fun τ =>
      (hk.differentiable (by simp) (τ, cir s)).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (cir s)))
    have hunit : ∀ τ, ∑ j, k (τ, cir s) j * k (τ, cir s) j = 1 := fun τ => by
      rw [hkf]; exact rn_dot (hne τ s)
    have horth : ∀ τ, ∑ j, fderiv ℝ k (τ, cir s) (1, 0) j * k (τ, cir s) j = 0 := by
      intro τ
      have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.1 (hd1 τ) j).mul (hasDerivAt_pi.1 (hd1 τ) j)
      have h2 : (fun τ => ∑ j, k (τ, cir s) j * k (τ, cir s) j) = fun _ => 1 := funext hunit
      have h3 := h1.unique ((hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ => hunit τ))
      have h4 : ∑ j, (fderiv ℝ k (τ, cir s) (1, 0) j * k (τ, cir s) j +
        k (τ, cir s) j * fderiv ℝ k (τ, cir s) (1, 0) j) =
          2 * ∑ j, fderiv ℝ k (τ, cir s) (1, 0) j * k (τ, cir s) j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4] at h3; linarith
    have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one
    have := huniq (radialNormalize (Γ 0 s)) (fun τ => k (τ, cir s))
      (by simp only [cir, hkf, f, hσ0])
      (fun τ _ => (hd1 τ).continuousAt.continuousWithinAt) (fun τ hτ => by
        refine (hd1 τ).congr_deriv ?_
        have hp : ((τ, cir s) : ℝ × P2) ∈ Icc (0 : ℝ) 1 ×ˢ BirkhoffGlobalSection.unitCircle :=
          ⟨Ico_subset_Icc_self hτ, hcc s⟩
        ext i
        have he := fun i => hVe i _ hp
        simp only at he
        simp only [W, he, horth, zero_mul, sub_zero])
    rw [← this]
    simp only [cir, hkf, f, hσ1]
  -- the flow preserves the sphere
  have hsph : ∀ x, dot4 x x = 1 → ∀ t, dot4 (ψ t x) (ψ t x) = 1 := by
    intro x hx
    let q : ℝ → ℝ := fun t => dot4 (ψ t x) (ψ t x) - 1
    let m : ℝ → ℝ := fun t => -2 * ∑ j, V j (t, ψ t x) * ψ t x j
    have hψx : ∀ j, Continuous fun t => ψ t x j := fun j =>
      (continuous_apply j).comp (hψt x).continuous
    have hm : Continuous m := continuous_const.mul (continuous_finset_sum _ fun j _ =>
      ((hV j).continuous.comp (continuous_id.prodMk (hψt x).continuous)).mul (hψx j))
    have hq : ∀ t, HasDerivAt q (m t * q t) t := by
      intro t
      have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.1 (hψd t x) j).mul (hasDerivAt_pi.1 (hψd t x) j)).sub_const 1
      refine h1.congr_deriv ?_
      simp only [q, m, dot4, W, Fin.sum_univ_four]; ring
    -- integrating factor
    let I : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, m r
    have hI : ∀ t, HasDerivAt I (m t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
        hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt
    have hz : ∀ t, HasDerivAt (fun t => q t * Real.exp (-I t)) 0 t := fun t => by
      refine ((hq t).mul (hI t).neg.exp).congr_deriv ?_
      ring
    intro t
    have h2 := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv) t 0
    have h3 : q 0 = 0 := by simp only [q, hψ0, hx, sub_self]
    simp only [h3, zero_mul] at h2
    have := (mul_eq_zero.1 h2).resolve_right (Real.exp_pos _).ne'
    simp only [q] at this; linarith
  have hψ1 : ContDiff ℝ ∞ (ψ 1) := hψs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u => ψ 1 (e₀ u), ⟨hψ1.comp he₀.1, fun u hu v hv h =>
    he₀.2.1 hu hv ((hψb 1).1 h), fun u hu => ?_⟩, fun u => ?_, ?_⟩
  · have h1 : fderiv ℝ (fun u => ψ 1 (e₀ u)) u = (fderiv ℝ (ψ 1) (e₀ u)).comp (fderiv ℝ e₀ u) :=
      fderiv_comp u (hψ1.differentiable (by simp) _) (he₀.1.differentiable (by simp) u)
    rw [h1]; exact (hψi 1 _).comp (he₀.2.2 u hu)
  · exact norm_eq_one.2 (hsph _ (norm_eq_one.1 (hs₀ u)) 1)
  · have : (fun u => ψ 1 (e₀ u)) '' unitCircle = ψ 1 '' (e₀ '' unitCircle) := (image_image _ _ _).symm
    rw [this, hb₀, ← range_comp]
    exact congrArg range (funext hknot)

end HryniewiczCriterion

open HryniewiczCriterion

open Set
open scoped ContDiff

private theorem solution (Γ : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s])
    (e₀ : Plane → R4) (he₀ : IsSmoothDiskEmbedding e₀) (hs₀ : ∀ u, euclidNorm (e₀ u) = 1)
    (hb₀ : e₀ '' unitCircle = range fun s => radialNormalize (Γ 0 s)) :
    ∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (Γ 1 s) :=
  exists_spanning_disk_of_isotopy_aux Γ hΓ hper hinj hli e₀ he₀ hs₀ hb₀

end

namespace HryniewiczCriterion

open Set
open scoped ContDiff

/-- Isotopic knots in the three-sphere bound disks together. Let `Γ` be a smooth family of `1`-periodic
loops in `ℝ⁴ \ {0}` which, for `τ ∈ [0, 1]`, are embedded and immersed after radial projection to the unit
sphere. If the radial projection of `Γ 0` bounds a smoothly embedded closed disk in the sphere, then so
does the radial projection of `Γ 1`. -/
theorem exists_spanning_disk_of_isotopy (Γ : ℝ → ℝ → R4)
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hper : ∀ τ s, Γ τ (s + 1) = Γ τ s)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s t μ : ℝ, 0 < μ → Γ τ s = μ • Γ τ t → ∃ n : ℤ, s = t + n)
    (hli : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, LinearIndependent ℝ ![Γ τ s, deriv (Γ τ) s])
    (e₀ : Plane → R4) (he₀ : IsSmoothDiskEmbedding e₀) (hs₀ : ∀ u, euclidNorm (e₀ u) = 1)
    (hb₀ : e₀ '' unitCircle = range fun s => radialNormalize (Γ 0 s)) :
    ∃ e : Plane → R4, IsSmoothDiskEmbedding e ∧ (∀ u, euclidNorm (e u) = 1) ∧
      e '' unitCircle = range fun s => radialNormalize (Γ 1 s) := by
  first
  | exact _root_.solution Γ hΓ hper hinj hli e₀ he₀ hs₀ hb₀
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
