import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_leafCoordinates
import Theorems.Thm_FiniteEnergyPlane_exists_mobius_eq_three_points
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_comp_mobius_of_compatible

section




/-! Normalization of embedded disks along the characteristic leaves. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem exists_normalized_comp_mobius_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (A : Set ℂ) (hA : A ⊆ closedBall 0 1) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) :
    ∃ (a : ℂ) (α : ℝ) (φ : ℂ → ℂ) (c : ℝ → ℂ), ‖a‖ < 1 ∧
      (∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) ∧
      IsEmbeddedHoloDisk H J e z₀ A (fun z => w (φ z)) ∧
      (fun z => w (φ z)) '' closedBall 0 1 = w '' closedBall 0 1 ∧
      HasDiskBoundary e z₀ A (fun z => w (φ z)) c ∧
      SameLeaf e (c 0) 1 ∧ SameLeaf e (c (1 / 4)) Complex.I ∧ SameLeaf e (c (1 / 2)) (-1) := by
  obtain ⟨hes, hρ, -, heinj, -⟩ := id he
  have hcb : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have heinj' : InjOn e (closedBall 0 1) := heinj.mono hcb
  have hzV : charField e z₀ = 0 :=
    (hz₀.2.1 z₀ (hcb (ball_subset_closedBall hz₀.1))).2 rfl
  obtain ⟨E, b, -, -, hEb, hsph, -, hjoin, -, hloop⟩ :=
    exists_leafCoordinates e hes z₀ hz₀.1 hzV hL hS
  -- the boundary loop is transverse
  obtain ⟨⟨-, hsm, hne0, hhol, -, c, hcA, hcw⟩, hinjw, -⟩ := id hw
  simp only [Finset.coe_empty, diff_empty] at hsm hne0 hhol hinjw
  have hsurj : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t, ccwLoop 1 t = z := by
    intro z hz
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h2 := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, Complex.ofReal_one, one_mul] at h2
    rw [ccwLoop, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by field_simp]
    simpa using h2
  obtain ⟨C, hC1, -, -, -, hCpos, hCuniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ he
    (closedBall 0 1) (isCompact_closedBall _ _) hcb w hsm hne0 hhol
    (fun z hz => by
      obtain ⟨t, rfl⟩ := hsurj z hz
      exact ⟨c t, hA (hcA t).1, (hcA t).2.symm⟩)
    ⟨0, by simp, 1 / 2, by simp; norm_num, fun h => by
      have := hinjw (by simp) (by simp; norm_num) h
      norm_num at this⟩
  obtain rfl : c = C := hCuniq c fun t => ⟨hA (hcA t).1, (hcA t).2⟩
  have hcz : ∀ t, c t ≠ z₀ := fun t => sub_ne_zero.1 (hcw.2.2.1 t)
  obtain ⟨θ, hθc, hθm, hθ1, hθ⟩ := hloop c hC1 (fun t => hA (hcA t).1) (fun t => (hCpos t).ne') hcw
  -- parameters of the three leaves
  have hθsurj : ∀ x, ∃ t, θ t = x := by
    have hn : ∀ n : ℕ, θ n = θ 0 + n ∧ θ (-n) = θ 0 - n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hθ1 n
        have h2 := hθ1 (-(n : ℝ) - 1)
        rw [show -(n : ℝ) - 1 + 1 = -n by ring] at h2
        push_cast
        rw [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring]
        constructor <;> linarith [ih.1, ih.2]
    intro x
    obtain ⟨n, hn1⟩ := exists_nat_ge |x - θ 0|
    have h2 := abs_le.1 hn1
    exact mem_range_of_exists_le_of_exists_ge hθc ⟨-n, by rw [(hn n).2]; linarith⟩
      ⟨n, by rw [(hn n).1]; linarith⟩
  obtain ⟨t₁, ht₁⟩ := hθsurj 0
  obtain ⟨t₂, ht₂⟩ := hθsurj (1 / 4)
  obtain ⟨t₃, ht₃⟩ := hθsurj (1 / 2)
  have h12 : t₁ < t₂ := hθm.lt_iff_lt.1 (by rw [ht₁, ht₂]; norm_num)
  have h23 : t₂ < t₃ := hθm.lt_iff_lt.1 (by rw [ht₂, ht₃]; norm_num)
  have h31 : t₃ < t₁ + 1 := hθm.lt_iff_lt.1 (by rw [hθ1, ht₁, ht₃]; norm_num)
  obtain ⟨a, α, ha, hφ1, hφ2, hφ3⟩ := exists_mobius_eq_three_points t₁ t₂ t₃ h12 h23 h31
  obtain ⟨hwφ, himg⟩ := isEmbeddedHoloDisk_comp_mobius_of_compatible H hH J hJ e z₀ A w hw a ha α
  obtain ⟨c', hc'⟩ := id hwφ.1.2.2.2.2.2
  have hq0 : ccwLoop 1 0 = 1 := by simp [ccwLoop]
  have hq1 : ccwLoop 1 (1 / 4) = Complex.I := by
    rw [ccwLoop, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]
    push_cast; rw [Complex.exp_pi_div_two_mul_I]; simp
  have hq2 : ccwLoop 1 (1 / 2) = -1 := by
    rw [ccwLoop, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]; simp
  -- the leaf through a boundary point
  have key : ∀ s t q : ℝ, θ t = q →
      Complex.exp (α * Complex.I) * ((ccwLoop 1 s - a) / (1 - (starRingEnd ℂ) a * ccwLoop 1 s)) =
        ccwLoop 1 t → SameLeaf e (c' s) (ccwLoop 1 q) := by
    intro s t q ht hφ
    have h1 : e (c' s) = e (c t) := by
      rw [← (hc'.1 s).2, ← (hcA t).2, ← hφ]
    have h2 : c' s = c t := heinj' (hA (hc'.1 s).1) (hA (hcA t).1) h1
    have hqs : ccwLoop 1 q ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, ccwLoop, Complex.ofReal_one, one_mul,
        Complex.norm_exp_ofReal_mul_I]
    have hqz : ccwLoop 1 q ≠ z₀ := fun h => by
      have := hz₀.1; rw [← h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hqs] at this
      exact lt_irrefl _ this
    have hb0 := (hEb (c t) (hA (hcA t).1) (hcz t)).2
    have hbq := (hsph _ hqs).2
    obtain ⟨σ, hσ0, hσ1, hσ⟩ := hjoin (c t) (hA (hcA t).1) (hcz t) _ (sphere_subset_closedBall hqs)
      hqz (by rw [(hsph _ hqs).1, hθ, ht]) (by rw [hbq]; exact hb0)
    rw [h2]
    exact ⟨σ, 0, _, hσ0, hσ1, by rw [uIcc_of_le (by rw [hbq]; linarith)]; exact hσ⟩
  refine ⟨a, α, _, c', ha, fun z => rfl, hwφ, himg, hc', ?_, ?_, ?_⟩
  · have := key 0 t₁ 0 ht₁ (by rw [hq0]; exact hφ1)
    rwa [hq0] at this
  · have := key (1 / 4) t₂ (1 / 4) ht₂ (by rw [hq1]; exact hφ2)
    rwa [hq1] at this
  · have := key (1 / 2) t₃ (1 / 2) ht₃ (by rw [hq2]; exact hφ3)
    rwa [hq2] at this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (A : Set ℂ) (hA : A ⊆ closedBall 0 1) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) :
    ∃ (a : ℂ) (α : ℝ) (φ : ℂ → ℂ) (c : ℝ → ℂ), ‖a‖ < 1 ∧
      (∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) ∧
      IsEmbeddedHoloDisk H J e z₀ A (fun z => w (φ z)) ∧
      (fun z => w (φ z)) '' closedBall 0 1 = w '' closedBall 0 1 ∧
      HasDiskBoundary e z₀ A (fun z => w (φ z)) c ∧
      SameLeaf e (c 0) 1 ∧ SameLeaf e (c (1 / 4)) Complex.I ∧ SameLeaf e (c (1 / 2)) (-1) :=
  exists_normalized_comp_mobius_aux H hH J hJ e ρ he z₀ hz₀ hL hS A hA w hw

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Normalization of embedded `J̃`-holomorphic disks along the characteristic leaves. Let `e` embed the disk of
radius `ρ > 1` into `S` with nicely elliptic point `z₀`, with all leaves of the closed unit disk issuing from `z₀`
and reaching the unit circle, and with `e*λ₀(i z) > 0` there. Let `w` be an embedded `J̃`-holomorphic disk whose
boundary loop lies in `e(A)`, `A` a subset of the closed unit disk, and winds once around `e z₀`. Then for some disk
automorphism `φ` the disk `w ∘ φ`, which has the same properties and the same image, has a boundary loop
`c` in `A` such that `c(0)`, `c(1/4)`, `c(1/2)` lie on the characteristic leaves through `1`, `i`, `-1`. -/
theorem exists_normalized_comp_mobius (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (A : Set ℂ) (hA : A ⊆ closedBall 0 1) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) :
    ∃ (a : ℂ) (α : ℝ) (φ : ℂ → ℂ) (c : ℝ → ℂ), ‖a‖ < 1 ∧
      (∀ z, φ z = Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) ∧
      IsEmbeddedHoloDisk H J e z₀ A (fun z => w (φ z)) ∧
      (fun z => w (φ z)) '' closedBall 0 1 = w '' closedBall 0 1 ∧
      HasDiskBoundary e z₀ A (fun z => w (φ z)) c ∧
      SameLeaf e (c 0) 1 ∧ SameLeaf e (c (1 / 4)) Complex.I ∧ SameLeaf e (c (1 / 2)) (-1) := by
  first
  | exact _root_.solution H hH J hJ e ρ he z₀ hz₀ hL hS A hA w hw
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
