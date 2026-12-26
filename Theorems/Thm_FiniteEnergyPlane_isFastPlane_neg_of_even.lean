import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_even_level_symmetry
import Theorems.Thm_FiniteEnergyPlane_xiCoordC_neg_of_even
import Mathlib.Tactic

section


set_option autoImplicit false

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem isFastPlane_neg_aux (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hP : P.IsPrime)
    (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    IsFastPlane H J (fun z => -u z) ∧ IsNondegenerateEnd H (fun z => -u z) cylInf P 1 := by
  obtain ⟨sS, sa, sp, sH, sl, so, sR, -⟩ := even_level_symmetry H he
  have dH : ∀ x, fderiv ℝ H (-x) = -fderiv ℝ H x := fun x => by
    ext v
    have := sH x (-v)
    rw [neg_neg, map_neg] at this
    simpa using this
  have lc : ∀ x v : V 1, liouvilleCLM x v = liouville x v := fun x v => by
    simp [liouvilleCLM, liouville, omega0, dot, Fin.sum_univ_four]; ring
  have dL : ∀ x : V 1, liouvilleCLM (-x) = -liouvilleCLM x := fun x => by
    ext v
    have := sl x (-v)
    rw [neg_neg, ← lc, ← lc, map_neg] at this
    simpa using this
  have hJt : ∀ y, Jtilde H J (-y) = Jtilde H J y := by
    intro y
    ext v i
    simp only [Jtilde, sp, sS, dH, dL, sR, hJe]
    simp
  have hd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) z v, fderiv ℝ (fun z => -f z) z v = -fderiv ℝ f z v :=
    fun f z v => by rw [fderiv_fun_neg]; rfl
  have hen : ∀ φ z, energyDensity H φ (fun z => -u z) z = energyDensity H φ u z := by
    intro φ z
    simp only [energyDensity, sa, sp, ds, dt, hd, sl, so]
  have hnd : IsNondegenerateEnd H (fun z => -u z) cylInf P 1 := by
    obtain ⟨d, c, b, hb, h1, h2⟩ := huP
    refine ⟨d, c + P.T / 2, b, hb, ?_, ?_⟩
    · simpa only [endA, sa] using h1
    · intro ε hε
      obtain ⟨s₀, h3⟩ := h2 ε hε
      refine ⟨s₀, fun s hs' t => ?_⟩
      have := h3 s hs' t
      simp only [endW, sp] at this ⊢
      rw [← add_assoc, hs, ← neg_sub_neg, neg_neg, neg_neg, ← norm_neg, ← smul_neg, neg_sub]
      exact this
  refine ⟨⟨⟨hu.1.1.neg, fun z hz => neg_ne_zero.2 (hu.1.2.1 z hz), fun z hz => ?_, ?_⟩, ⟨P, hP, hnd⟩, ?_⟩, hnd⟩
  · obtain ⟨h1, h2⟩ := hu.1.2.2.1 z hz
    refine ⟨h1.neg, ?_⟩
    simp only [JHolomorphic.dbarJ, hJt, hd, map_neg] at h2 ⊢
    rw [← neg_add, h2, neg_zero]
  · have := hu.1.2.2.2
    simp only [energy, hen]
    exact this
  · have hpi : piDs H (fun z => -u z) = piDs H u := by
      funext z
      simp only [piDs, sp, ds, hd]
      rw [← xiCoordC_neg_of_even H he]
      congr 1
      · rw [neg_neg]
      · simp only [piXi, sl, sR]; rw [neg_sub, smul_neg]; abel
    have := hu.2.2
    simp only [HasWindPi, hpi] at this ⊢
    exact this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hP : P.IsPrime)
    (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    IsFastPlane H J (fun z => -u z) ∧ IsNondegenerateEnd H (fun z => -u z) cylInf P 1 :=
  isFastPlane_neg_aux H he J hJe P hP hs u hu huP

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with `J (-x) = J x`, and let `P` be a prime periodic Reeb orbit with `x(t + T/2) = -x(t)`. If `u` is a fast finite-energy plane asymptotic to `P`, then so is `-u`. -/
theorem isFastPlane_neg_of_even (H : V 1 → ℝ) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hP : P.IsPrime)
    (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (u : ℂ → V 1) (hu : IsFastPlane H J u)
    (huP : IsNondegenerateEnd H u cylInf P 1) :
    IsFastPlane H J (fun z => -u z) ∧ IsNondegenerateEnd H (fun z => -u z) cylInf P 1 := by
  first
  | exact _root_.solution H he J hJe P hP hs u hu huP
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
