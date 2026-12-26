import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_leafCoordinates
import Theorems.Thm_FiniteEnergyPlane_exists_normalized_comp_mobius
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_ahead
import Theorems.Thm_FiniteEnergyPlane_proj_notMem_range_of_tendsto_disk
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

section




/-! Normalized embedded disks without a convergent subsequence. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem msn_mono {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {A B : Set ℂ}
    {w : ℂ → V 1} {c : ℝ → ℂ} (h : IsEmbeddedHoloDisk H J e z₀ A w)
    (hc : HasDiskBoundary e z₀ B w c) : IsEmbeddedHoloDisk H J e z₀ B w := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, -⟩, hemb⟩ := h
  exact ⟨⟨h₁, h₂, h₃, h₄, h₅, c, hc⟩, hemb⟩

private theorem exists_seq_embeddedHoloDisk_noncompact_normalized_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall 0 1 ∧ z₀ ∉ K ∧
      ∃ (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ),
        (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
        (∀ n, HasDiskBoundary e z₀ K (u n) (c n)) ∧
        (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
        (∀ n, SameLeaf e (c n 0) 1 ∧ SameLeaf e (c n (1 / 4)) Complex.I ∧
          SameLeaf e (c n (1 / 2)) (-1)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ℂ → V 1,
          IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) v →
          ¬ TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) ∅ := by
  obtain ⟨⟨ρ, heD, hz₀⟩, heP, hS, hL, -, -⟩ := id he
  obtain ⟨hes, hρ, -, heinj, -⟩ := id heD
  have hcb : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have heinj' : Set.InjOn e (closedBall 0 1) := heinj.mono hcb
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hzV : charField e z₀ = 0 := (hz₀.2.1 z₀ (hcb (hbc hz₀.1))).2 rfl
  obtain ⟨E, b, -, hbcont, hEb, -, hcpt, -, hcurve, -⟩ :=
    exists_leafCoordinates e hes z₀ hz₀.1 hzV hL hS
  -- the largest exit time on a loop
  have hmax : ∀ (w : ℂ → V 1) (k : ℝ → ℂ), HasDiskBoundary e z₀ (ball 0 1) w k →
      ∃ t₀, ∀ t, b (k t) ≤ b (k t₀) := by
    intro w k hk
    have hkc : Continuous k := by
      have : Continuous fun t => k t - z₀ + z₀ := hk.2.1.add continuous_const
      simpa using this
    have hkp : Function.Periodic k 1 := fun t => by have := hk.2.2.1 t; simpa using this
    have hbk : Continuous (fun t => b (k t)) := hbcont.comp_continuous hkc fun t =>
      ⟨hbc (hk.1 t).1, sub_ne_zero.1 (hk.2.2.2.1 t)⟩
    have hcp := Function.Periodic.compact_of_continuous (f := fun t => b (k t)) (c := 1)
      (fun t => by simp only [hkp t]) one_ne_zero hbk
    obtain ⟨-, ⟨t₀, rfl⟩, ht₀⟩ := hcp.exists_isGreatest (Set.range_nonempty _)
    exact ⟨t₀, fun t => ht₀ ⟨t, rfl⟩⟩
  -- disks whose boundary loop has exit times at most `M`
  set A : ℝ → Set ℂ := fun M => {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ M} with hA
  have hAb : ∀ M, A M ⊆ ball 0 1 := fun M z hz => hz.1
  have hbd : ∀ (w : ℂ → V 1) (k : ℝ → ℂ) (M : ℝ), HasDiskBoundary e z₀ (ball 0 1) w k →
      (∀ t, b (k t) ≤ M) → HasDiskBoundary e z₀ (A M) w k := fun w k M hk hM =>
    ⟨fun t => ⟨⟨(hk.1 t).1, sub_ne_zero.1 (hk.2.2.2.1 t), hM t⟩, (hk.1 t).2⟩, hk.2⟩
  obtain ⟨c₀, hc₀⟩ := id hu₀.1.2.2.2.2.2
  obtain ⟨s₀, hs₀⟩ := hmax u₀ c₀ hc₀
  set M₀ := b (c₀ s₀) with hM₀
  set T : Set ℝ := {M | M ≤ M₀ ∧ ∃ w, IsEmbeddedHoloDisk H J e z₀ (A M) w ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w z) ∉ Set.range P.x} with hT
  have hTne : T.Nonempty := ⟨M₀, le_rfl, u₀, msn_mono hu₀ (hbd u₀ c₀ M₀ hc₀ hs₀), hdis⟩
  have hTbd : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro M ⟨-, w, hw, -⟩
    obtain ⟨k, hk⟩ := hw.1.2.2.2.2.2
    have := (hk.1 0).1
    exact (hEb _ (hbc this.1) this.2.1).2.trans this.2.2
  obtain ⟨M, -, hMlim, hMT⟩ := exists_seq_tendsto_sInf hTne hTbd
  -- normalized representatives
  have hrep : ∀ n, ∃ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ (A (M n)) u ∧
      HasDiskBoundary e z₀ (A (M n)) u c ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, proj H (u z) ∉ Set.range P.x) ∧
      SameLeaf e (c 0) 1 ∧ SameLeaf e (c (1 / 4)) Complex.I ∧ SameLeaf e (c (1 / 2)) (-1) := by
    intro n
    obtain ⟨-, w, hw, hwd⟩ := hMT n
    obtain ⟨a, α, φ, c, -, -, h1, h2, h3, h4⟩ := exists_normalized_comp_mobius H hH J hJ e ρ heD z₀ hz₀
      hL hS (A (M n)) ((hAb _).trans hbc) w hw
    refine ⟨fun z => w (φ z), c, h1, h3, fun z hz => ?_, h4⟩
    have : w (φ z) ∈ w '' closedBall 0 1 := h2 ▸ Set.mem_image_of_mem _ hz
    obtain ⟨y, hy, hyz⟩ := this
    show proj H (w (φ z)) ∉ _
    rw [← hyz]; exact hwd y hy
  choose u c hu hc hud hleaf using hrep
  have hub : ∀ n, HasDiskBoundary e z₀ (ball 0 1) (u n) (c n) := fun n =>
    ⟨fun t => ⟨hAb _ ((hc n).1 t).1, ((hc n).1 t).2⟩, (hc n).2⟩
  have huB : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n) := fun n => msn_mono (hu n) (hub n)
  refine ⟨{z | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ z₀ ∧ b z ≤ M₀}, hcpt M₀, fun z hz => hz.1,
    fun h => h.2.1 rfl, u, c, huB, fun n => ⟨fun t => ⟨?_, ((hc n).1 t).2⟩, (hc n).2⟩, hud, hleaf, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ((hc n).1 t).1
    exact ⟨hbc h1, h2, h3.trans (hMT n).1⟩
  -- no subsequence converges
  intro φ hφ v hv hconv
  have hvd := proj_notMem_range_of_tendsto_disk H hH J hJ P hP e z₀ he v hv (fun n => u (φ n))
    (fun n => huB _) (fun n => hud _) hconv
  obtain ⟨k, hk⟩ := id hv.1.2.2.2.2.2
  have hsphc : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, ccwLoop, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  -- the limit loop stays in the open disk
  have hkb : ∀ t, k t ∈ ball (0 : ℂ) 1 := by
    intro t
    by_contra hcon
    have h1 : k t ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      rw [mem_ball_zero_iff, not_lt] at hcon
      exact le_antisymm (mem_closedBall_zero_iff.1 (hk.1 t).1) hcon
    have h2 : e (k t) ∈ Set.range P.x := heP ▸ Set.mem_image_of_mem _ h1
    obtain ⟨τ, hτ⟩ := h2
    refine hvd _ (hsphc t) ?_
    have h3 := proj_smul_eq_of_mem_energySurface H hH (P.x τ) (P.mem τ) 1 one_pos
    rw [one_smul] at h3
    rw [(hk.1 t).2, ← hτ, h3]
    exact ⟨τ, rfl⟩
  have hkB : HasDiskBoundary e z₀ (ball 0 1) v k := ⟨fun t => ⟨hkb t, (hk.1 t).2⟩, hk.2⟩
  -- pointwise convergence of the loops
  have hkle : ∀ t, b (k t) ≤ sInf T := by
    intro t
    have h1 : Tendsto (fun n => u (φ n) (ccwLoop 1 t)) atTop (𝓝 (v (ccwLoop 1 t))) := by
      have h2 := (hconv (closedBall 0 1) (by simp) (isCompact_closedBall _ _) 0).tendsto_at (hsphc t)
      have h3 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (V 1) 0).continuous.tendsto
        _).comp h2
      simpa [Function.comp_def, iteratedFDerivWithin_zero_apply] using h3
    haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hemb : IsClosedEmbedding ((closedBall (0 : ℂ) 1).restrict e) :=
      (hes.continuous.comp continuous_subtype_val).isClosedEmbedding
        (Set.injOn_iff_injective.1 heinj')
    have h4 : Tendsto (fun n => c (φ n) t) atTop (𝓝 (k t)) := by
      have h5 : Tendsto (fun n => (⟨c (φ n) t, hbc ((hub (φ n)).1 t).1⟩ : closedBall (0 : ℂ) 1)) atTop
          (𝓝 ⟨k t, (hk.1 t).1⟩) := by
        rw [hemb.isInducing.tendsto_nhds_iff]
        have h6 : v (ccwLoop 1 t) = e (k t) := (hk.1 t).2
        have h7 : ∀ n, u (φ n) (ccwLoop 1 t) = e (c (φ n) t) := fun n => ((hub (φ n)).1 t).2
        simp only [h6, h7] at h1
        exact h1
      exact (continuous_subtype_val.tendsto _).comp h5
    have hkD : k t ∈ closedBall (0 : ℂ) 1 \ {z₀} := ⟨(hk.1 t).1, sub_ne_zero.1 (hk.2.2.2.1 t)⟩
    have h8 : Tendsto (fun n => b (c (φ n) t)) atTop (𝓝 (b (k t))) :=
      (hbcont _ hkD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Eventually.of_forall fun n =>
        ⟨hbc ((hub (φ n)).1 t).1, sub_ne_zero.1 ((hub (φ n)).2.2.2.1 t)⟩⟩)
    exact le_of_tendsto_of_tendsto' h8 (hMlim.comp hφ.tendsto_atTop)
      fun n => ((hc (φ n)).1 t).1.2.2
  -- a disk further out contradicts the choice of the infimum
  obtain ⟨v', c', hv', hc', hvd', hout⟩ := exists_embeddedHoloDisk_ahead H hH J hJ P e ρ heD z₀ hz₀ hL
    hS v (msn_mono hv hkB) k hkB hvd
  obtain ⟨t₁, ht₁⟩ := hmax v' c' hc'
  obtain ⟨t₀, s, σ, hs, hσ0, hσs, hσ⟩ := hout t₁
  have h1 := (hcurve σ s hs.le (by rw [hσ0]; exact sub_ne_zero.1 (hk.2.2.2.1 t₀)) hσ).2.2
  rw [hσ0, hσs] at h1
  have h2 : b (c' t₁) < sInf T := by linarith [hkle t₀]
  have h3 : b (c' t₁) ∈ T :=
    ⟨h2.le.trans (csInf_le hTbd ⟨le_rfl, u₀, msn_mono hu₀ (hbd u₀ c₀ M₀ hc₀ hs₀), hdis⟩), v',
      msn_mono hv' (hbd v' c' _ hc' ht₁), hvd'⟩
  exact absurd (csInf_le hTbd h3) (not_le.2 h2)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall 0 1 ∧ z₀ ∉ K ∧
      ∃ (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ),
        (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
        (∀ n, HasDiskBoundary e z₀ K (u n) (c n)) ∧
        (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
        (∀ n, SameLeaf e (c n 0) 1 ∧ SameLeaf e (c n (1 / 4)) Complex.I ∧
          SameLeaf e (c n (1 / 2)) (-1)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ℂ → V 1,
          IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) v →
          ¬ TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) ∅ :=
  exists_seq_embeddedHoloDisk_noncompact_normalized_aux H hH J hJ P hP e z₀ he u₀ hu₀ hdis

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Proposition 3.2 (i), (iii), (v); Hryniewicz (2014), § 3.2.
Let `e` be a special spanning disk for the prime orbit `P`, and let `u₀` be an embedded `J̃`-holomorphic disk with
boundary loop in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`. Then there are a compact set `K` in the closed unit disk with
`z₀ ∉ K` and a sequence of embedded `J̃`-holomorphic disks `u n`, with boundary loops in `e` of the open disk and
in `e(K)`, winding once around `e z₀`, disjoint from `ℝ × x(ℝ)`, whose boundary points at `1, i, -1` lie on the
characteristic leaves through `1, i, -1`, such that no subsequence converges in `C^∞` on the closed disk to an
embedded `J̃`-holomorphic disk with boundary loop in `e` of the closed disk winding once around `e z₀`. -/
theorem exists_seq_embeddedHoloDisk_noncompact_normalized (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u₀)
    (hdis : ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u₀ z) ∉ Set.range P.x) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall 0 1 ∧ z₀ ∉ K ∧
      ∃ (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ),
        (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n)) ∧
        (∀ n, HasDiskBoundary e z₀ K (u n) (c n)) ∧
        (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x) ∧
        (∀ n, SameLeaf e (c n 0) 1 ∧ SameLeaf e (c n (1 / 4)) Complex.I ∧
          SameLeaf e (c n (1 / 2)) (-1)) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ℂ → V 1,
          IsEmbeddedHoloDisk H J e z₀ (closedBall 0 1) v →
          ¬ TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) ∅ := by
  first
  | exact _root_.solution H hH J hJ P hP e z₀ he u₀ hu₀ hdis
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
