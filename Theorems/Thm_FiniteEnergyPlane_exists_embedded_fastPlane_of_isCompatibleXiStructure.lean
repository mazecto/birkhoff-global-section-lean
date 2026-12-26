import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_jtilde_id_sub_jtilde_zero_apply
import Theorems.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_exists_period_lower_bound
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_family_isCompatibleXiStructure
import Theorems.Thm_FiniteEnergyPlane_eventually_exists_embedded_fastPlane_of_family
import Theorems.Thm_FiniteEnergyPlane_embeddedFastPlaneSet_singleton_nonempty
import Theorems.Thm_FiniteEnergyPlane_linksNontrivially_of_embedded_fastPlane
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendsto_embeddedFastPlane_of_tendsto
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_of_contDiffOn_prod

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJF

/-- `J̃` only depends on the restriction of `J` to the contact planes. -/
private lemma jtilde_congr (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J J' : V 1 → V 1 →L[ℝ] V 1)
    (h : ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J x v = J' x v) (y : V 1) (hxS : proj H y ∈ energySurface H) :
    Jtilde H J y = Jtilde H J' y := by
  rw [← sub_eq_zero, jtilde_sub_jtilde_eq_comp]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, jtilde_id_sub_jtilde_zero_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, sub_eq_zero]
  refine h _ hxS _ ?_
  obtain ⟨-, r1, r2, -⟩ := reeb_spec H hH _ hxS
  have hD : 0 < fderiv ℝ H (proj H y) (proj H y) := hH.2.2 _ hxS
  have lin : ∀ (x a b c : V 1) (s t : ℝ), liouville x (a - s • b - t • c) = liouville x a - s * liouville x b - t * liouville x c := by
    intro x a b c s t
    simp only [liouville, omega0, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have e : ∀ (r : ℝ) (f g : Fin (2 * (1 + 1)) → ℝ), ∑ i, f i * (r * g i) = r * ∑ i, f i * g i := fun r f g => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e]; ring
  have l0 : ∀ x : V 1, liouville x x = 0 := by
    intro x
    simp [liouville, omega0, dot, j0, Fin.sum_univ_succ]
    try ring
  refine ⟨?_, ?_⟩
  · rw [lin, l0, r1]; ring
  · rw [map_sub, map_sub, map_smul, map_smul, r2]; simp only [smul_eq_mul]; field_simp; ring

private lemma fast_congr (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J J' : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (h : ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → J x v = J' x v) (u : ℂ → V 1) (hu : IsFastPlane H J u) : IsFastPlane H J' u := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hu
  refine ⟨⟨h1, h2, fun z hz => ⟨(h3 z hz).1, ?_⟩, h4⟩, h5, h6⟩
  have := (h3 z hz).2
  unfold JHolomorphic.dbarJ at this ⊢
  rwa [← jtilde_congr H hH J J' h (u z) (((jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 _ (h2 z hz)).1)]

private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J₀ u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ u : ℂ → V 1, IsFastPlane H J u ∧ IsNondegenerateEnd H u cylInf P 1 ∧ IsEmbeddedPlane u := by
  obtain ⟨Jt, hsm, hJt, hends⟩ := exists_contDiff_family_isCompatibleXiStructure H hH J₀ J hJ₀ hJ
  obtain ⟨P', hP', hr, ⟨p, hp, hpP⟩, hlink⟩ := linksNontrivially_of_embedded_fastPlane H hH P hP hQ J₀ hJ₀ u₀ hu₀ hu₀P hu₀e
  obtain ⟨a, ha, haT⟩ := exists_period_lower_bound H hH
  have hγT : ∀ Q : ReebOrbit H, a / 2 < Q.T := fun Q => by have := haT Q; linarith
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hp
    simp at this
  set A : Set ℝ := {s | ∃ f : ℂ → V 1, IsFastPlane H (Jt s) f ∧ IsNondegenerateEnd H f cylInf P 1 ∧ IsEmbeddedPlane f} with hA
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun s ⟨f, h1, h2, h3⟩ =>
    eventually_exists_embedded_fastPlane_of_family H hH Jt hsm hJt P (hQ P le_rfl).2 s f h1 h2 h3
  have hAc : IsClosed A := by
    refine IsSeqClosed.isClosed fun s s₀ hs hs₀ => ?_
    have hpl : ∀ k, (embeddedFastPlaneSet H (Jt (s k)) P {p} (a / 2)).Nonempty := fun k => by
      obtain ⟨f, h1, h2, h3⟩ := hs k
      exact embeddedFastPlaneSet_singleton_nonempty H hH P hQ (Jt (s k)) (hJt _) f h1 h2 h3 (a / 2) (by positivity) (hγT P) p hp hpP
    choose v hv using hpl
    have cst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => H) H univ := fun _ _ _ _ U hU =>
      Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU
    have hJc : JHolomorphic.TendstoCInftyLocOn (fun k => Jt (s k)) (Jt s₀) univ :=
      JHolomorphic.tendstoCInftyLocOn_of_contDiffOn_prod Jt univ isOpen_univ hsm.contDiffOn s s₀ hs₀
    obtain ⟨-, -, w, ⟨⟨h1, h2, -, -⟩, h3⟩, -⟩ := exists_subseq_tendsto_embeddedFastPlane_of_tendsto H hH (fun _ => H) (fun _ => hH) cst
      (Jt s₀) (hJt _) (fun k => Jt (s k)) (fun k => hJt _) hJc P hP (hQ P le_rfl).2 (fun _ => P) (fun _ => rfl) (fun _ => rfl)
      P' hP' hr hlink (a / 2) (by positivity) hγT {p} isCompact_singleton (by simpa using hp0.symm) (by
        rintro y rfl
        have := proj_smul_eq_of_mem_energySurface H hH y hp 1 one_pos
        rw [one_smul] at this
        rwa [this]) v hv
    exact ⟨w, h1, h2, h3⟩
  have h0 : (0 : ℝ) ∈ A := ⟨u₀, fast_congr H hH J₀ (Jt 0) hJ₀ (fun x hx v hv => (hends x hx v hv).1.symm) u₀ hu₀, hu₀P, hu₀e⟩
  have hAu : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨0, h0⟩
  obtain ⟨f, h1, h2, h3⟩ : (1 : ℝ) ∈ A := hAu ▸ mem_univ _
  exact ⟨f, fast_congr H hH (Jt 1) J (hJt 1) (fun x hx v hv => (hends x hx v hv).2) f h1, h2, h3⟩

end CJF

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J₀ u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ u : ℂ → V 1, IsFastPlane H J u ∧ IsNondegenerateEnd H u cylInf P 1 ∧ IsEmbeddedPlane u :=
  CJF.main H hH P hP hQ J₀ hJ₀ u₀ hu₀ hu₀P hu₀e J hJ

end

namespace FiniteEnergyPlane

/-- Hryniewicz (2014), Lemma 3.13. Let `P` be a prime periodic Reeb orbit on a strictly star-shaped level in `ℝ⁴` such that
every periodic orbit of period at most that of `P` is nondegenerate with Conley–Zehnder index at least `3`. If there is an
embedded fast finite-energy `J̃₀`-holomorphic plane asymptotic to `P` for one compatible `J₀`, then there is one for every
compatible `J`. -/
theorem exists_embedded_fastPlane_of_isCompatibleXiStructure (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J₀ u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ u : ℂ → V 1, IsFastPlane H J u ∧ IsNondegenerateEnd H u cylInf P 1 ∧ IsEmbeddedPlane u := by
  first
  | exact _root_.solution H hH P hP hQ J₀ hJ₀ u₀ hu₀ hu₀P hu₀e J hJ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
