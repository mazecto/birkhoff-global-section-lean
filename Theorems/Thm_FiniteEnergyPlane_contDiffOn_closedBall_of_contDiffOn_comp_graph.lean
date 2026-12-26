import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

section




namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem contDiffOn_closedBall_of_contDiffOn_comp_graph_proof {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (Φ : ℂ × E → F)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r)) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ 1 ξ (closedBall 0 1)) (hξr : Set.MapsTo ξ (closedBall 0 1) (ball 0 r))
    (hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Bijective
      ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r) (z, ξ z)).comp
        (ContinuousLinearMap.inr ℝ ℂ E)))
    (hu : ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1)) :
    ContDiffOn ℝ ∞ ξ (closedBall 0 1) := by
  set D : Set ℂ := closedBall (0 : ℂ) 1 with hD
  set S : Set (ℂ × E) := D ×ˢ ball (0 : E) r with hS
  have hDu : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  have hSu : UniqueDiffOn ℝ S := hDu.prod isOpen_ball.uniqueDiffOn
  have hmaps : Set.MapsTo (fun z => (z, ξ z)) D S := fun z hz => ⟨hz, hξr hz⟩
  set L : ℂ → ℂ × E →L[ℝ] F := fun z => fderivWithin ℝ Φ S (z, ξ z) with hL
  set A : ℂ → E →L[ℝ] F := fun z => (L z).comp (ContinuousLinearMap.inr ℝ ℂ E) with hA
  -- each `A z` is an isomorphism
  have hequiv : ∀ z ∈ D, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = A z := by
    intro z hz
    refine ⟨(LinearEquiv.ofBijective (A z : E →ₗ[ℝ] F) (hinv z hz)).toContinuousLinearEquiv, ?_⟩
    ext v; rfl
  -- the derivative identity
  have hkey : ∀ z ∈ D, fderivWithin ℝ ξ D z =
      (ContinuousLinearMap.inverse (A z)).comp
        (fderivWithin ℝ (fun z => Φ (z, ξ z)) D z - (L z).comp (ContinuousLinearMap.inl ℝ ℂ E)) := by
    intro z hz
    have hΦd : HasFDerivWithinAt Φ (L z) S (z, ξ z) :=
      ((hΦ.differentiableOn (by simp)) _ (hmaps hz)).hasFDerivWithinAt
    have hξd : HasFDerivWithinAt ξ (fderivWithin ℝ ξ D z) D z :=
      ((hξ.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun z => (z, ξ z))
        ((ContinuousLinearMap.id ℝ ℂ).prod (fderivWithin ℝ ξ D z)) D z :=
      (hasFDerivWithinAt_id z D).prodMk hξd
    have hc := hΦd.comp z hg hmaps
    have heq := hc.fderivWithin (hDu z hz)
    obtain ⟨e, he⟩ := hequiv z hz
    have h1 : (A z).comp (fderivWithin ℝ ξ D z) =
        fderivWithin ℝ (fun z => Φ (z, ξ z)) D z - (L z).comp (ContinuousLinearMap.inl ℝ ℂ E) := by
      rw [show fderivWithin ℝ (fun z => Φ (z, ξ z)) D z = (L z).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod (fderivWithin ℝ ξ D z)) from heq]
      ext v
      · simp only [hA, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
        rw [← map_sub]
        congr 1
        ext <;> simp
    rw [← h1, ← he, ContinuousLinearMap.inverse_equiv, ← ContinuousLinearMap.comp_assoc]
    ext v
    simp
  -- bootstrap
  have hstep : ∀ n : ℕ, ContDiffOn ℝ (n + 1 : ℕ) ξ D := by
    intro n
    induction n with
    | zero => simpa using hξ
    | succ n ih =>
      have hg : ContDiffOn ℝ (n + 1 : ℕ) (fun z => (z, ξ z)) D := contDiffOn_id.prodMk ih
      have hLc : ContDiffOn ℝ (n + 1 : ℕ) L D := by
        have : ContDiffOn ℝ (n + 1 : ℕ) (fderivWithin ℝ Φ S) S :=
          hΦ.fderivWithin hSu (by exact_mod_cast le_top)
        exact this.comp hg hmaps
      have hAc : ContDiffOn ℝ (n + 1 : ℕ) A D :=
        hLc.clm_comp contDiffOn_const
      have hIc : ContDiffOn ℝ (n + 1 : ℕ) (fun z => ContinuousLinearMap.inverse (A z)) D := by
        intro z hz
        obtain ⟨e, he⟩ := hequiv z hz
        have : ContDiffAt ℝ (n + 1 : ℕ) ContinuousLinearMap.inverse (A z) := by
          rw [← he]; exact contDiffAt_map_inverse e
        exact this.comp_contDiffWithinAt z (hAc z hz)
      have hDuc : ContDiffOn ℝ (n + 1 : ℕ) (fderivWithin ℝ (fun z => Φ (z, ξ z)) D) D :=
        hu.fderivWithin hDu (by exact_mod_cast le_top)
      have hRc : ContDiffOn ℝ (n + 1 : ℕ) (fun z => (ContinuousLinearMap.inverse (A z)).comp
          (fderivWithin ℝ (fun z => Φ (z, ξ z)) D z - (L z).comp (ContinuousLinearMap.inl ℝ ℂ E))) D :=
        hIc.clm_comp (hDuc.sub (hLc.clm_comp contDiffOn_const))
      have hderiv : ContDiffOn ℝ (n + 1 : ℕ) (fderivWithin ℝ ξ D) D :=
        hRc.congr hkey
      have := (contDiffOn_succ_iff_fderivWithin (n := ((n + 1 : ℕ) : WithTop ℕ∞)) hDu).2
        ⟨ih.differentiableOn (by simp), by simp, hderiv⟩
      simpa using this
  refine contDiffOn_infty.2 fun n => ?_
  exact (hstep n).of_le (by exact_mod_cast Nat.le_succ n)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (Φ : ℂ × E → F)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r)) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ 1 ξ (closedBall 0 1)) (hξr : Set.MapsTo ξ (closedBall 0 1) (ball 0 r))
    (hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Bijective
      ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r) (z, ξ z)).comp
        (ContinuousLinearMap.inr ℝ ℂ E)))
    (hu : ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1)) :
    ContDiffOn ℝ ∞ ξ (closedBall 0 1) :=
  contDiffOn_closedBall_of_contDiffOn_comp_graph_proof r Φ hΦ ξ hξ hξr hinv hu

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Smoothness of a section from smoothness of its image under a fibrewise chart. Let `S` be the
product of the closed unit disk `D ⊆ ℂ` and the ball `B(0, r) ⊆ E`, and let `Φ : ℂ × E → F` be smooth
on `S` (derivatives within `S`). Let `ξ : ℂ → E` be `C¹` on `D` with values in `B(0, r)`, such that the
partial derivative of `Φ` in the `E`-direction at `(z, ξ z)` (taken within `S`) is bijective for every
`z ∈ D`. If `z ↦ Φ (z, ξ z)` is smooth on `D`, then `ξ` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_contDiffOn_comp_graph {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (Φ : ℂ × E → F)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r)) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ 1 ξ (closedBall 0 1)) (hξr : Set.MapsTo ξ (closedBall 0 1) (ball 0 r))
    (hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Bijective
      ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r) (z, ξ z)).comp
        (ContinuousLinearMap.inr ℝ ℂ E)))
    (hu : ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1)) :
    ContDiffOn ℝ ∞ ξ (closedBall 0 1) := by
  first
  | exact _root_.solution r Φ hΦ ξ hξ hξr hinv hu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
