import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_FlowCalculus_fderiv_comp_time_space_apply

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Manifold

/-- A smooth cutoff function: `1` near the compact set `K`, compact support in the open set `U`. -/
private theorem cld_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨L', hL', hKL', hLU'⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, hr, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ E) (isOpen_interior (s := L)) hL'.isClosed hLU'
  have hsL : tsupport χ ⊆ L := by
    rw [tsupport, hs]; exact closure_minimal interior_subset hL.isClosed
  refine ⟨χ, hχ.contDiff, HasCompactSupport.of_support_subset_isCompact hL (subset_closure.trans hsL),
    hsL.trans hLU, fun x => hr ⟨x, rfl⟩, ?_⟩
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hKL') fun x hx => (h1 x).1 (interior_subset hx)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The exterior derivative of a one-form. -/
private noncomputable def cldD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : E → E →L[ℝ] ℝ) (p u w : E) : ℝ :=
  fderiv ℝ α p u w - fderiv ℝ α p w u

private noncomputable def cldA : ℂ × ℝ := ((1 : ℂ), 0)
private noncomputable def cldB : ℂ × ℝ := (Complex.I, 0)
private noncomputable def cldC : ℂ × ℝ := (0, 1)

private theorem cld_dec (w : ℂ × ℝ) : w = w.1.re • cldA + w.1.im • cldB + w.2 • cldC := by
  ext <;> simp [cldA, cldB, cldC]

private noncomputable def cldY (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  cldD α p cldB cldC • cldA + cldD α p cldC cldA • cldB + cldD α p cldA cldB • cldC

private theorem cldY_ker (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p w : ℂ × ℝ) : cldD α p (cldY α p) w = 0 := by
  rw [cld_dec w]
  simp only [cldY, cldD, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cldY_snd (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : (cldY α p).2 = cldD α p cldA cldB := by
  simp [cldY, cldA, cldB, cldC]

/-- Pushing the plane `s = 0` along the Reeb field of a contact form on `ℂ × ℝ`. -/
private theorem cld_push (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U) (hα : ContDiffOn ℝ ∞ α U)
    (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, cldD α (z, 0) cldA cldB ≠ 0)
    (hcont : ∀ z ∈ K, α (z, 0) (cldY α (z, 0)) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
  -- the Reeb field
  have hDα : ContDiffOn ℝ ∞ (fun p => fderiv ℝ α p) U := hα.fderiv_of_isOpen hU (by simp)
  have hd : ∀ u w, ContDiffOn ℝ ∞ (fun p => cldD α p u w) U := fun u w =>
    ((hDα.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      ((hDα.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hY : ContDiffOn ℝ ∞ (cldY α) U :=
    (((hd _ _).smul contDiffOn_const).add ((hd _ _).smul contDiffOn_const)).add ((hd _ _).smul contDiffOn_const)
  have hαY : ContDiffOn ℝ ∞ (fun p => α p (cldY α p)) U := hα.clm_apply hY
  set U₁ : Set (ℂ × ℝ) := U ∩ {p | α p (cldY α p) ≠ 0} with hU₁
  have hU₁o : IsOpen U₁ := hαY.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  set K₀ : Set (ℂ × ℝ) := (fun z : ℂ => (z, (0 : ℝ))) '' K with hK₀
  have hK₀c : IsCompact K₀ := hK.image (by fun_prop)
  have hK₀U : K₀ ⊆ U₁ := by rintro _ ⟨z, hz, rfl⟩; exact ⟨hKU z hz, hcont z hz⟩
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := cld_cutoff K₀ U₁ hK₀c hU₁o hK₀U
  set X : ℂ × ℝ → ℂ × ℝ := fun p => (χ p * (α p (cldY α p))⁻¹) • cldY α p with hX
  have hXs : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U₁
    · have hn := hU.mem_nhds hp.1
      exact ((hχ.contDiffAt).mul ((hαY.contDiffAt hn).inv hp.2)).smul (hY.contDiffAt hn)
    · have : X =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hp (hχU h)] with q hq
        simp [hX, image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq this
  obtain ⟨Φ, hΦ, hΦ0, hΦa, hΦd, hΦi, -⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hXs
    ⟨tsupport χ, hχc, fun y hy => by simp [hX, image_eq_zero_of_notMem_tsupport hy]⟩
  -- the good neighbourhood
  obtain ⟨N, hNo, hKN, hN⟩ : ∃ N : Set (ℂ × ℝ), IsOpen N ∧ K₀ ⊆ N ∧ ∀ p ∈ N, p ∈ U₁ ∧ χ p = 1 ∧ (X p).2 ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝ˢ K₀, p ∈ U₁ ∧ χ p = 1 ∧ (X p).2 ≠ 0 := by
      refine (Filter.eventually_of_mem (hU₁o.mem_nhdsSet.2 hK₀U) fun _ h => h).and (hχ1.and ?_)
      rw [eventually_nhdsSet_iff_forall]
      rintro _ ⟨z, hz, rfl⟩
      refine (continuous_snd.comp hXs.continuous).continuousAt.eventually_ne ?_
      have : χ (z, 0) = 1 := hχ1.self_of_nhdsSet _ ⟨z, hz, rfl⟩
      simp only [hX, Function.comp, Prod.smul_snd, this, one_mul, cldY_snd, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (hcont z hz)) (hdens z hz)
    obtain ⟨N, hN, h2, h3⟩ := eventually_nhdsSet_iff_exists.1 h1
    exact ⟨N, hN, h2, h3⟩
  have hXα : ∀ p ∈ N, α p (X p) = 1 ∧ ∀ w, cldD α p (X p) w = 0 := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hN p hp
    constructor
    · simp only [hX, h2, one_mul, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ h1.2
    · intro w
      have := cldY_ker α p w
      simp only [cldD, hX, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this ⊢
      rw [← mul_sub, this, mul_zero]
  have hcΦ : Continuous fun q : ℝ × (ℂ × ℝ) => Φ q.1 q.2 := hΦ.continuous
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z ∈ K, ∀ s : ℝ, |s| < ε → Φ s (z, 0) ∈ N := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ K, Φ s (z, 0) ∈ N := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      have hc : Continuous fun q : ℝ × ℂ => Φ q.1 (q.2, 0) :=
        hcΦ.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact hc.continuousAt.eventually (hNo.mem_nhds (by simpa [hΦ0] using hKN ⟨z, hz, rfl⟩))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun z hz s hs => h (by simpa using hs) z hz⟩
  -- the flow preserves `α`
  have hinv : ∀ z ∈ K, ∀ s : ℝ, |s| < ε → ∀ v, α (Φ s (z, 0)) (fderiv ℝ (Φ s) (z, 0) v) = α (z, 0) v := by
    intro z hz s hs v
    have hder : ∀ t : ℝ, |t| < ε → HasDerivAt (fun t => α (Φ t (z, 0)) (fderiv ℝ (Φ t) (z, 0) v)) 0 t := by
      intro t ht
      have hp := hεN z hz t ht
      have hpU := (hN _ hp).1.1
      have d1 : HasFDerivAt α (fderiv ℝ α (Φ t (z, 0))) (Φ t (z, 0)) :=
        ((hα.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
      have d2 := d1.comp_hasDerivAt t (hΦd t (z, 0))
      have d3 := FlowCalculus.spatial_differential_hasDerivAt (fun _ => X) (hXs.comp contDiff_snd) Φ hΦ hΦd
        t (z, 0) v
      have d4 := d2.clm_apply d3
      refine d4.congr_deriv ?_
      set w := fderiv ℝ (Φ t) (z, 0) v
      set p := Φ t (z, 0)
      have e1 : HasFDerivAt (fun q => α q (X q))
          ((α p).comp (fderiv ℝ X p) + (fderiv ℝ α p).flip (X p)) p :=
        d1.clm_apply (hXs.differentiable (by simp) p).hasFDerivAt
      have e2 : (fun q => α q (X q)) =ᶠ[𝓝 p] fun _ => 1 := by
        filter_upwards [hNo.mem_nhds hp] with q hq using (hXα q hq).1
      have e3 := e1.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq e2)
      have e4 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L w) e3
      have e5 := (hXα p hp).2 w
      simp only [cldD, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, Function.comp_apply] at e4 e5 ⊢
      change fderiv ℝ α p (X p) w + α p (fderiv ℝ X p w) = 0
      linarith
    have hconv : Convex ℝ (ball (0 : ℝ) ε) := convex_ball _ _
    have := hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun t => α (Φ t (z, 0)) (fderiv ℝ (Φ t) (z, 0) v))
      (fun t ht => (hder t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_ball ht]
        ext; simp [(hder t (by simpa using ht)).deriv]) (mem_ball_self hε)
      (show s ∈ ball (0 : ℝ) ε by simpa using hs)
    simp only [hΦ0] at this
    rw [← this]
    have : Φ 0 = id := funext hΦ0
    rw [this]; simp
  -- orbits do not return
  have hret : ∀ z ∈ K, ∀ s : ℝ, |s| < ε → (Φ s (z, 0)).2 = 0 → s = 0 := by
    intro z hz s hs h0
    by_contra hne
    have hd2 : ∀ t, HasDerivAt (fun t => (Φ t (z, 0)).2) (X (Φ t (z, 0))).2 t := fun t =>
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt t (hΦd t (z, 0))
    have h00 : (Φ 0 (z, 0)).2 = 0 := by rw [hΦ0]
    have hs' := abs_lt.1 hs
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero h
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (by rw [h0, h00]) fun t _ => hd2 t
      exact (hN _ (hεN z hz c (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩))).2.2 hc0
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero h
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (by rw [h0, h00]) fun t _ => hd2 t
      exact (hN _ (hεN z hz c (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩))).2.2 hc0
  refine ⟨ε / 2, half_pos hε, fun h hh hsupp hhε => ?_⟩
  have hh0 : ∀ z ∉ K, h =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds fun h' => hz (hsupp h')] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hinc : ContDiff ℝ ∞ fun z : ℂ => (z, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hincd : ∀ z v : ℂ, fderiv ℝ (fun z : ℂ => (z, (0 : ℝ))) z v = (v, 0) := fun z v => by
    have : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
      (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
    rw [this.fderiv]; simp
  set Θ : ℂ → ℂ × ℝ := fun z => Φ (h z) (z, 0) with hΘ
  have hΘs : ContDiff ℝ ∞ Θ := hΦ.comp (hh.prodMk hinc)
  have hoff : ∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0) := fun z hz => by
    filter_upwards [hh0 z hz] with w hw
    simp only [hΘ, hw, hΦ0]
  have hform : ∀ z v, fderiv ℝ Θ z v = fderiv ℝ h z v • X (Θ z) + fderiv ℝ (Φ (h z)) (z, 0) (v, 0) := by
    intro z v
    have := FlowCalculus.fderiv_comp_time_space_apply Φ h (fun z : ℂ => (z, (0 : ℝ))) z
      (hΦ.differentiable (by simp) _) (hh.differentiable (by simp) z) (hinc.differentiable (by simp) z) v
    rw [(hΦd _ _).deriv, hincd] at this
    exact this
  have hε2 : ∀ z, |h z| < ε := fun z => (hhε z).trans (by linarith)
  have hα1 : ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
    intro z hz v
    have hp := hεN z hz (h z) (hε2 z)
    rw [hform, map_add, map_smul, hinv z hz _ (hε2 z), (hXα _ hp).1, smul_eq_mul, mul_one, add_comm]
  refine ⟨Θ, hΘs, fun z w hzw => ?_, fun z => ?_, hoff, fun z hz => (hN _ (hεN z hz _ (hε2 z))).1.1, hα1⟩
  · have key : ∀ z w : ℂ, z ∈ K → Θ z = Θ w → z = w := by
      intro z w hz hzw
      have h1 : Φ (h z - h w) (z, 0) = (w, 0) := by
        have : Φ (-h w) (Θ z) = Φ (-h w) (Θ w) := by rw [hzw]
        simp only [hΘ, hΦa, neg_add_cancel, hΦ0] at this
        rw [← this]; congr 1; ring
      have h2 := hret z hz (h z - h w) (by
        have := abs_sub (h z) (h w); linarith [hhε z, hhε w]) (by rw [h1])
      rw [h2, hΦ0] at h1
      exact congrArg Prod.fst h1
    by_cases hz : z ∈ K
    · exact key z w hz hzw
    by_cases hw : w ∈ K
    · exact (key w z hw hzw.symm).symm
    · rw [(hoff z hz).eq_of_nhds, (hoff w hw).eq_of_nhds] at hzw
      exact congrArg Prod.fst hzw
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hz : z ∈ K
    · rw [hform] at hv
      have hp : fderiv ℝ (Φ (h z)) (z, 0) (X (z, 0)) = X (Θ z) := by
        have a1 : (fun s => Φ (h z) (Φ s (z, 0))) = fun s => Φ (h z + s) (z, 0) := funext fun s => hΦa _ _ _
        have a2 : HasDerivAt (fun s => Φ (h z) (Φ s (z, 0))) (fderiv ℝ (Φ (h z)) (z, 0) (X (z, 0))) 0 := by
          have b1 : HasFDerivAt (Φ (h z)) (fderiv ℝ (Φ (h z)) (z, 0)) (Φ 0 (z, 0)) := by
            rw [hΦ0]
            exact ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
          have b2 := hΦd 0 (z, 0)
          rw [hΦ0] at b2
          exact b1.comp_hasDerivAt 0 b2
        have a3 : HasDerivAt (fun s => Φ (h z + s) (z, 0)) (X (Θ z)) 0 := by
          have := hΦd (h z + 0) (z, 0)
          have := this.comp_const_add (h z) 0
          simpa [hΘ] using this
        rw [a1] at a2
        exact a2.unique a3
      rw [← hp, ← map_smul, ← map_add] at hv
      have h1 := (injective_iff_map_eq_zero _).1 (hΦi (h z) (z, 0)) _ hv
      have h2 := congrArg Prod.snd h1
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, add_zero, Prod.snd_zero] at h2
      have h3 : fderiv ℝ h z v = 0 := (mul_eq_zero.1 h2).resolve_right (hN _ (hKN ⟨z, hz, rfl⟩)).2.2
      rw [h3, zero_smul, zero_add] at h1
      exact congrArg Prod.fst h1
    · rw [(hoff z hz).fderiv_eq, hincd] at hv
      exact congrArg Prod.fst hv

private theorem exists_embedding_pullback_eq_add_fderiv_aux (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0) ≠ 0)
    (hcont : ∀ z ∈ K,
      (fderiv ℝ α (z, 0) (Complex.I, 0) (0, 1) - fderiv ℝ α (z, 0) (0, 1) (Complex.I, 0)) * α (z, 0) (1, 0) +
      (fderiv ℝ α (z, 0) (0, 1) (1, 0) - fderiv ℝ α (z, 0) (1, 0) (0, 1)) * α (z, 0) (Complex.I, 0) +
      (fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0)) * α (z, 0) (0, 1) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v :=
  cld_push α U hU hα K hK hKU hdens (fun z hz => by
    rw [cldY, map_add, map_add, map_smul, map_smul, map_smul]; exact hcont z hz)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0) ≠ 0)
    (hcont : ∀ z ∈ K,
      (fderiv ℝ α (z, 0) (Complex.I, 0) (0, 1) - fderiv ℝ α (z, 0) (0, 1) (Complex.I, 0)) * α (z, 0) (1, 0) +
      (fderiv ℝ α (z, 0) (0, 1) (1, 0) - fderiv ℝ α (z, 0) (1, 0) (0, 1)) * α (z, 0) (Complex.I, 0) +
      (fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0)) * α (z, 0) (0, 1) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v :=
  exists_embedding_pullback_eq_add_fderiv_aux α U hU hα K hK hKU hdens hcont

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Changing a one-form on the slice `s = 0` of `ℂ × ℝ` by an exact form. Let `α` be a smooth one-form on an open set `U` that contains `K × {0}`,
`K` compact, such that on `K × {0}` both `dα(∂ₓ, ∂_y)` and the coefficient of `α ∧ dα` are nonzero. There is `ε > 0` such that for every smooth
`h` with support in `K` and `|h| < ε` there is an injective immersion `Θ : ℂ → ℂ × ℝ`, equal to `z ↦ (z, 0)` near every point off `K`, that maps `K`
into `U` and satisfies `Θ*α = ι*α + dh` on `K`, where `ι z = (z, 0)`. -/
theorem exists_embedding_pullback_eq_add_fderiv (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0) ≠ 0)
    (hcont : ∀ z ∈ K,
      (fderiv ℝ α (z, 0) (Complex.I, 0) (0, 1) - fderiv ℝ α (z, 0) (0, 1) (Complex.I, 0)) * α (z, 0) (1, 0) +
      (fderiv ℝ α (z, 0) (0, 1) (1, 0) - fderiv ℝ α (z, 0) (1, 0) (0, 1)) * α (z, 0) (Complex.I, 0) +
      (fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0)) * α (z, 0) (0, 1) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
  first
  | exact _root_.solution α U hU hα K hK hKU hdens hcont
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
