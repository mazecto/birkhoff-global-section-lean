import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_leafCoordinates
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.Thm_FiniteEnergyPlane_exists_local_disk_family
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

section




/-! Embedded disks can be moved outward along the characteristic leaves. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem msnp_ccw_norm (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  rw [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

private theorem msnp_ccw_cont : Continuous (ccwLoop 1) := by unfold ccwLoop; fun_prop

private theorem msnp_ccw_surj (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ∃ t, ccwLoop 1 t = z := by
  refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [h1, Complex.ofReal_one, one_mul] at h2
  rw [ccwLoop, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by field_simp]
  simpa using h2

private theorem msnp_ccw_eq (x y : ℝ) (h : ccwLoop 1 x = ccwLoop 1 y) : ∃ n : ℤ, x = y + n := by
  rw [ccwLoop, ccwLoop, Complex.ofReal_one, one_mul, one_mul, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h2 := congrArg Complex.im hn
  have h3 : 2 * Real.pi * x = 2 * Real.pi * y + n * (2 * Real.pi) := by simpa using h2
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : 2 * Real.pi * x = 2 * Real.pi * (y + n) := by rw [h3]; ring
  exact mul_left_cancel₀ hpi.ne' this

/-- A lift of degree one is onto, and equivariant under integers. -/
private theorem msnp_lift (θ : ℝ → ℝ) (hθc : Continuous θ) (hθ1 : ∀ t, θ (t + 1) = θ t + 1) :
    (∀ (n : ℤ) t, θ (t + n) = θ t + n) ∧ ∀ x, ∃ t, θ t = x := by
  have hn : ∀ (n : ℤ) t, θ (t + n) = θ t + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 := hθ1 (t + n)
      have h2 := ih t
      push_cast at h2 ⊢
      rw [← add_assoc, h1, h2]; ring
    | pred n ih =>
      intro t
      have h1 := hθ1 (t + (-(n : ℝ) - 1))
      have h2 := ih t
      push_cast at h2 ⊢
      rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, h2] at h1
      linarith
  refine ⟨hn, fun x => ?_⟩
  have h1 := hn ⌊x - θ 0⌋ 0
  have h2 := hn (⌊x - θ 0⌋ + 1) 0
  push_cast at h2
  exact mem_range_of_exists_le_of_exists_ge hθc ⟨_, by rw [h1]; linarith [Int.floor_le (x - θ 0)]⟩
    ⟨_, by rw [h2]; linarith [Int.lt_floor_add_one (x - θ 0)]⟩

private theorem exists_embeddedHoloDisk_ahead_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (v : ℂ → V 1) (hv : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 1) v c)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (v z) ∉ range P.x) :
    ∃ (v' : ℂ → V 1) (c' : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v' ∧
      HasDiskBoundary e z₀ (ball 0 1) v' c' ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, proj H (v' z) ∉ range P.x) ∧
      ∀ t, ∃ (t₀ s : ℝ) (σ : ℝ → ℂ), 0 < s ∧ σ 0 = c t₀ ∧ σ s = c' t ∧
        ∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ := by
  obtain ⟨hes, hρ, -, heinj, -⟩ := id he
  have hcb : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have heinj' : InjOn e (closedBall 0 1) := heinj.mono hcb
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hzV : charField e z₀ = 0 := (hz₀.2.1 z₀ (hcb (hbc hz₀.1))).2 rfl
  obtain ⟨E, b, hEc, hbcont, hEb, -, -, hjoin, -, hloop⟩ :=
    exists_leafCoordinates e hes z₀ hz₀.1 hzV hL hS
  -- the boundary loop of every embedded disk crosses each leaf once
  have hlift : ∀ (w : ℂ → V 1) (k : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (ball 0 1) w →
      HasDiskBoundary e z₀ (ball 0 1) w k →
      (∀ t s, E (k t) = E (k s) → k t = k s) ∧ ∀ q ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, E (k t) = q := by
    intro w k hw hk
    obtain ⟨⟨-, hsm, hne0, hhol, -, -⟩, hinjw, -⟩ := id hw
    simp only [Finset.coe_empty, diff_empty] at hsm hne0 hhol hinjw
    obtain ⟨C, hC1, hCper, -, -, hCpos, hCuniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ he
      (closedBall 0 1) (isCompact_closedBall _ _) hcb w hsm hne0 hhol
      (fun z hz => by
        obtain ⟨t, rfl⟩ := msnp_ccw_surj z hz
        exact ⟨k t, hbc (hk.1 t).1, (hk.1 t).2.symm⟩)
      ⟨0, by simp, 1 / 2, by simp; norm_num, fun h => by
        have := hinjw (by simp) (by simp; norm_num) h
        norm_num at this⟩
    obtain rfl : k = C := hCuniq k fun t => ⟨hbc (hk.1 t).1, (hk.1 t).2⟩
    obtain ⟨θ, hθc, hθm, hθ1, hθ⟩ := hloop k hC1 (fun t => hbc (hk.1 t).1)
      (fun t => (hCpos t).ne') hk.2
    obtain ⟨hθn, hθs⟩ := msnp_lift θ hθc hθ1
    have hkn : ∀ (n : ℤ) t, k (t + n) = k t := fun n t => by simpa using (hCper.int_mul n) t
    refine ⟨fun t s h => ?_, fun q hq => ?_⟩
    · rw [hθ, hθ] at h
      obtain ⟨n, hn⟩ := msnp_ccw_eq _ _ h
      rw [← hθn] at hn
      rw [hθm.injective hn, hkn]
    · obtain ⟨x, rfl⟩ := msnp_ccw_surj q hq
      obtain ⟨t, rfl⟩ := hθs x
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      rw [← hθ, ← hkn ⌊t⌋ (Int.fract t), Int.fract_add_floor]
  -- the local family
  obtain ⟨ε, hε, Φ, hΦs, hΦ0, hΦd, hΦinj, -, -⟩ := exists_local_disk_family H hH J hJ e ρ he z₀ 1 hρ
    hz₀ v hv 1 le_rfl
  have hΦc : ContinuousOn Φ (Ioo (-ε) ε ×ˢ closedBall 0 1) := hΦs.continuousOn
  -- disjointness from the cylinder persists
  have hPc : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  have hPcl : IsClosed (range P.x) :=
    (Function.Periodic.compact_of_continuous P.periodic P.T_pos.ne' hPc).isClosed
  have hv0 : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 := by
    have := hv.1.2.2.1; simpa using this
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 →
      τ ∈ Ioo (-ε) ε → proj H (Φ (τ, z)) ∉ range P.x := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have h0 : ((0 : ℝ), z) ∈ Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1 := ⟨⟨by linarith, hε⟩, hz⟩
    have hp : ContinuousAt (proj H) (Φ (0, z)) := by
      rw [hΦ0 z hz]; exact (contDiffAt_aCoord_proj H hH _ (hv0 z hz)).2.continuousAt
    have h1 : Tendsto (fun p => proj H (Φ p)) (𝓝[Ioo (-ε) ε ×ˢ closedBall 0 1] (0, z))
        (𝓝 (proj H (Φ (0, z)))) := hp.tendsto.comp (hΦc _ h0)
    have h2 := h1.eventually (hPcl.isOpen_compl.mem_nhds
      (by rw [hΦ0 z hz]; exact hdis z hz : proj H (Φ (0, z)) ∈ (range P.x)ᶜ))
    rw [eventually_nhdsWithin_iff] at h2
    exact h2.mono fun p hp h3 h4 => hp ⟨h4, h3⟩
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδε, hδδ⟩ : ∃ δ > 0, δ < ε ∧ δ < δ₁ :=
    ⟨min ε δ₁ / 2, by positivity, by linarith [min_le_left ε δ₁, lt_min hε hδ₁],
      by linarith [min_le_right ε δ₁, lt_min hε hδ₁]⟩
  have hIo : ∀ τ ∈ Icc (-δ) δ, τ ∈ Ioo (-ε) ε := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- the boundary loops of the family
  have hex : ∀ τ : Icc (-δ) δ, ∃ k : ℝ → ℂ,
      HasDiskBoundary e z₀ (ball 0 1) (fun z => Φ (τ, z)) k := fun τ =>
    (hΦd τ (hIo τ τ.2)).1.2.2.2.2.2
  choose C hC using hex
  have hCb : ∀ τ t, C τ t ∈ closedBall (0 : ℂ) 1 := fun τ t => hbc ((hC τ).1 t).1
  have hCz : ∀ τ t, C τ t ≠ z₀ := fun τ t => sub_ne_zero.1 ((hC τ).2.2.2.1 t)
  have hCL := fun τ : Icc (-δ) δ => hlift _ _ (hΦd τ (hIo τ τ.2)) (hC τ)
  have hsphc : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, msnp_ccw_norm]
  have hCcont : Continuous (fun p : Icc (-δ) δ × ℝ => C p.1 p.2) := by
    haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hemb : IsClosedEmbedding ((closedBall (0 : ℂ) 1).restrict e) :=
      (hes.continuous.comp continuous_subtype_val).isClosedEmbedding (injOn_iff_injective.1 heinj')
    have h1 : Continuous (fun p : Icc (-δ) δ × ℝ =>
        (⟨C p.1 p.2, hCb _ _⟩ : closedBall (0 : ℂ) 1)) := by
      rw [hemb.isInducing.continuous_iff]
      have h2 : Continuous (fun p : Icc (-δ) δ × ℝ => Φ ((p.1 : ℝ), ccwLoop 1 p.2)) :=
        hΦc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
          (msnp_ccw_cont.comp continuous_snd)) fun p => ⟨hIo _ p.1.2, hsphc _⟩
      refine h2.congr fun p => ?_
      exact ((hC p.1).1 p.2).2
    exact continuous_subtype_val.comp h1
  -- the exit time as a function on the leaves
  have hβex : ∀ p : Icc (-δ) δ × sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, E (C p.1 t) = p.2 :=
    fun p => (hCL p.1).2 p.2 p.2.2
  choose tt htt htE using hβex
  set β : Icc (-δ) δ × sphere (0 : ℂ) 1 → ℝ := fun p => b (C p.1 (tt p)) with hβdef
  have hEs : ∀ τ t, E (C τ t) ∈ sphere (0 : ℂ) 1 := fun τ t => (hEb _ (hCb τ t) (hCz τ t)).1
  have hβ : ∀ τ t, β (τ, ⟨E (C τ t), hEs τ t⟩) = b (C τ t) := fun τ t => by
    simp only [hβdef]
    rw [(hCL τ).1 _ t (htE (τ, ⟨E (C τ t), hEs τ t⟩))]
  have hCD : ∀ p : Icc (-δ) δ × ℝ, C p.1 p.2 ∈ closedBall (0 : ℂ) 1 \ {z₀} := fun p =>
    ⟨hCb _ _, hCz _ _⟩
  have hβc : Continuous β := by
    let Q : Icc (-δ) δ × Icc (0 : ℝ) 1 → Icc (-δ) δ × sphere (0 : ℂ) 1 := fun p =>
      (p.1, ⟨E (C p.1 p.2), hEs _ _⟩)
    have hj : Continuous (fun p : Icc (-δ) δ × Icc (0 : ℝ) 1 => ((p.1, (p.2 : ℝ)) : Icc (-δ) δ × ℝ)) := by
      fun_prop
    have hQc : Continuous Q := continuous_fst.prodMk
      (((hEc.comp_continuous hCcont hCD).comp hj).subtype_mk _)
    have hQs : Function.Surjective Q := fun p =>
      ⟨(p.1, ⟨tt p, htt p⟩), Prod.ext rfl (Subtype.ext (htE p))⟩
    rw [(IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
    exact ((hbcont.comp_continuous hCcont hCD).comp hj).congr fun p => (hβ p.1 p.2).symm
  -- loops of different members do not meet
  have hβinj : ∀ q τ τ', β (τ, q) = β (τ', q) → τ = τ' := by
    intro q τ τ' h
    obtain ⟨σ, h1, h2, -⟩ := hjoin _ (hCb τ (tt (τ, q))) (hCz _ _) _ (hCb τ' (tt (τ', q))) (hCz _ _)
      ((htE (τ, q)).trans (htE (τ', q)).symm) h.ge
    have h3 : b (C τ (tt (τ, q))) - b (C τ' (tt (τ', q))) = 0 := sub_eq_zero.2 h
    rw [h3, h1] at h2
    have h4 := congrArg e h2
    rw [← ((hC τ).1 _).2, ← ((hC τ').1 _).2] at h4
    have := hΦinj ⟨hIo _ τ.2, hsphc _⟩ ⟨hIo _ τ'.2, hsphc _⟩ h4
    exact Subtype.ext (congrArg Prod.fst this)
  -- some member lies ahead on one leaf
  set o : Icc (-δ) δ := ⟨0, by linarith, hδ.le⟩ with ho
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, β (τ₁, ⟨1, h1s⟩) < β (o, ⟨1, h1s⟩) := by
    by_contra hcon
    push_neg at hcon
    have hle : -δ ≤ δ := by linarith
    set f : ℝ → ℝ := fun τ => β (projIcc (-δ) δ hle τ, ⟨1, h1s⟩) with hf
    have hfc : Continuous f := hβc.comp (continuous_projIcc.prodMk continuous_const)
    have hfi : InjOn f (Icc (-δ) δ) := fun x hx y hy h => by
      have := hβinj _ _ _ h
      rw [projIcc_of_mem hle hx, projIcc_of_mem hle hy] at this
      exact congrArg Subtype.val this
    have hf0 : f 0 = β (o, ⟨1, h1s⟩) := by
      simp only [hf]; rw [projIcc_of_mem hle (⟨by linarith, hδ.le⟩ : (0 : ℝ) ∈ Icc (-δ) δ)]
    have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    rcases hfc.continuousOn.strictMonoOn_of_injOn_Icc' hle hfi with h | h
    · have := h ⟨le_rfl, hle⟩ h0 (by linarith)
      rw [hf0] at this; exact absurd this (not_lt.2 (hcon _))
    · have := h h0 ⟨hle, le_rfl⟩ hδ
      rw [hf0] at this; exact absurd this (not_lt.2 (hcon _))
  -- hence on every leaf
  have hall : ∀ q, β (τ₁, q) < β (o, q) := by
    set g : ℝ → ℝ := fun x => β (τ₁, ⟨ccwLoop 1 x, mem_sphere_zero_iff_norm.2 (msnp_ccw_norm x)⟩) -
      β (o, ⟨ccwLoop 1 x, mem_sphere_zero_iff_norm.2 (msnp_ccw_norm x)⟩) with hg
    have hgc : Continuous g :=
      (hβc.comp (continuous_const.prodMk (msnp_ccw_cont.subtype_mk _))).sub
        (hβc.comp (continuous_const.prodMk (msnp_ccw_cont.subtype_mk _)))
    have hne : τ₁ ≠ o := fun h => by rw [h] at hτ₁; exact lt_irrefl _ hτ₁
    have hg0 : ∀ x, g x ≠ 0 := fun x h => hne (hβinj _ _ _ (sub_eq_zero.1 h))
    have hgneg : ∃ x, g x ≤ 0 := by
      refine ⟨0, ?_⟩
      have h1 : ccwLoop 1 0 = 1 := by simp [ccwLoop]
      simp only [hg, h1]; linarith
    intro q
    obtain ⟨x, hx⟩ := msnp_ccw_surj q q.2
    have hq : (⟨ccwLoop 1 x, mem_sphere_zero_iff_norm.2 (msnp_ccw_norm x)⟩ : sphere (0 : ℂ) 1) = q :=
      Subtype.ext hx
    by_contra hcon
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hgc hgneg
      ⟨x, by simp only [hg, hq]; linarith⟩
    exact hg0 y hy
  -- the conclusion
  refine ⟨fun z => Φ (τ₁, z), C τ₁, hΦd τ₁ (hIo _ τ₁.2), hC τ₁, fun z hz => ?_, fun t => ?_⟩
  · refine hδ₁' ?_ z hz hz (hIo _ τ₁.2)
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.2 ⟨τ₁.2.1, τ₁.2.2⟩) hδδ
  · set q : sphere (0 : ℂ) 1 := ⟨E (C τ₁ t), hEs τ₁ t⟩ with hq
    have h1 : b (C τ₁ t) < b (C o (tt (o, q))) := by
      have := hall q
      rwa [hq, hβ] at this
    obtain ⟨σ, h2, h3, h4⟩ := hjoin _ (hCb o (tt (o, q))) (hCz _ _) _ (hCb τ₁ t) (hCz _ _)
      (htE (o, q)) h1.le
    have h5 : C o (tt (o, q)) = c (tt (o, q)) := by
      refine heinj' (hCb _ _) (hbc (hc.1 _).1) ?_
      rw [← ((hC o).1 _).2, ← (hc.1 _).2]
      exact hΦ0 _ (hsphc _)
    exact ⟨tt (o, q), _, σ, by linarith, by rw [h2, h5], h3, h4⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (v : ℂ → V 1) (hv : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 1) v c)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (v z) ∉ range P.x) :
    ∃ (v' : ℂ → V 1) (c' : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v' ∧
      HasDiskBoundary e z₀ (ball 0 1) v' c' ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, proj H (v' z) ∉ range P.x) ∧
      ∀ t, ∃ (t₀ s : ℝ) (σ : ℝ → ℂ), 0 < s ∧ σ 0 = c t₀ ∧ σ s = c' t ∧
        ∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ :=
  exists_embeddedHoloDisk_ahead_aux H hH J hJ P e ρ he z₀ hz₀ hL hS v hv c hc hdis

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Embedded `J̃`-holomorphic disks can be moved outward. Let `e` embed the disk of radius `ρ > 1` into `S` with
nicely elliptic point `z₀`, with all leaves of the closed unit disk issuing from `z₀` and reaching the unit circle,
and with `e*λ₀(i z) > 0` there. Let `v` be an embedded `J̃`-holomorphic disk with boundary loop `e ∘ c`, `c` in the
open unit disk and winding once around `z₀`, and disjoint from `ℝ × x(ℝ)` for a periodic Reeb orbit `P = (x, T)`. Then there is
a disk `v'` with the same properties and boundary loop `e ∘ c'` such that every point `c'(t)` is
reached from some point `c(t₀)` in positive time along the characteristic field, inside the closed unit disk. -/
theorem exists_embeddedHoloDisk_ahead (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (v : ℂ → V 1) (hv : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 1) v c)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (v z) ∉ range P.x) :
    ∃ (v' : ℂ → V 1) (c' : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (ball 0 1) v' ∧
      HasDiskBoundary e z₀ (ball 0 1) v' c' ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, proj H (v' z) ∉ range P.x) ∧
      ∀ t, ∃ (t₀ s : ℝ) (σ : ℝ → ℂ), 0 < s ∧ σ 0 = c t₀ ∧ σ s = c' t ∧
        ∀ τ ∈ Icc 0 s, σ τ ∈ closedBall (0 : ℂ) 1 ∧
          HasDerivWithinAt σ (charField e (σ τ)) (Icc 0 s) τ := by
  first
  | exact _root_.solution H hH J hJ P e ρ he z₀ hz₀ hL hS v hv c hc hdis
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
