import Definitions.Def_HryniewiczCriterion_GlobalSection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

section


open HryniewiczCriterion
open scoped ContDiff
open scoped ContDiff Topology
open Filter
open Filter Topology

namespace HryniewiczCriterion

private lemma rb1_isClosed_closedUnitDisk : IsClosed closedUnitDisk :=
  isClosed_le (by fun_prop) continuous_const

private lemma rb1_isOpen_openUnitDisk : IsOpen openUnitDisk :=
  isOpen_lt (by fun_prop) continuous_const

private lemma rb1_isCompact_closedUnitDisk : IsCompact closedUnitDisk := by
  refine Metric.isCompact_of_isClosed_isBounded rb1_isClosed_closedUnitDisk ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset ?_
  intro u hu
  have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma rb1_openUnitDisk_subset : openUnitDisk ⊆ closedUnitDisk := fun u hu =>
  le_of_lt (show u 0 ^ 2 + u 1 ^ 2 < 1 from hu)

/-- Every unit vector is `(cos 2πt, sin 2πt)`. -/
private lemma rb1_cos_sin (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, Real.cos (2 * Real.pi * t) = a ∧ Real.sin (2 * Real.pi * t) = b := by
  set z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, ← sq, h]
  have hz : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨Complex.arg z / (2 * Real.pi), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (by positivity), Complex.cos_arg hz, hn, div_one]
  · rw [mul_div_cancel₀ _ (by positivity), Complex.sin_arg, hn, div_one]

/-- A point of the closed disk off the open disk is a circle point. -/
private lemma rb1_exists_circlePoint {v : Plane} (hv : v ∈ closedUnitDisk) (hv' : v ∉ openUnitDisk) :
    ∃ t, v = circlePoint t := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := hv
  have h2 : ¬ v 0 ^ 2 + v 1 ^ 2 < 1 := hv'
  obtain ⟨t, ht1, ht2⟩ := rb1_cos_sin (v 0) (v 1) (by linarith [not_lt.1 h2])
  refine ⟨t, ?_⟩
  ext j; fin_cases j
  · simp [circlePoint, ht1]
  · simp [circlePoint, ht2]

/-- `dH(x)(X_H(x)) = 0`. -/
private lemma rb1_dH_hvf (H : R4 → ℝ) (x : R4) :
    fderiv ℝ H x (hamiltonianVectorField H x) = 0 := by
  set X := hamiltonianVectorField H x
  have hX : X = ∑ i : Fin 4, X i • (Pi.single i (1 : ℝ) : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hX, map_sum]
  simp only [map_smul, smul_eq_mul, Fin.sum_univ_four]
  simp [X, hamiltonianVectorField, partialDeriv]
  ring

private lemma rb1_continuous_hvf {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) :
    Continuous (hamiltonianVectorField H) := by
  have hc : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by simp)
  have hp : ∀ i, Continuous fun x => partialDeriv H x i := fun i =>
    hc.clm_apply continuous_const
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact (hp 1).neg
  · exact hp 0
  · exact (hp 3).neg
  · exact hp 2

end HryniewiczCriterion

namespace HryniewiczCriterion

private lemma bppp_circle_mem (t : ℝ) : circlePoint t ∈ unitCircle := by
  show _ = _; simp [circlePoint]

/-- The page differential at a boundary point is tangent to the level. -/
private theorem bppm_tangent {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) {e : Plane → R4} (he : ContDiff ℝ ∞ e)
    (heS : e '' closedUnitDisk ⊆ energySurface H) (s : ℝ) (a : Plane) :
    fderiv ℝ H (e (circlePoint s)) (fderiv ℝ e (circlePoint s) a) = 0 := by
  set g : Plane → ℝ := fun u => fderiv ℝ H (e u) (fderiv ℝ e u a)
  have hg : Continuous g := ((hH.continuous_fderiv (by simp)).comp he.continuous).clm_apply
    ((he.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg0 : ∀ u ∈ openUnitDisk, g u = 0 := by
    intro u hu
    have h1 : HasFDerivAt (fun u => H (e u)) ((fderiv ℝ H (e u)).comp (fderiv ℝ e u)) u :=
      ((hH.differentiable (by simp)) (e u)).hasFDerivAt.comp u
        ((he.differentiable (by simp)) u).hasFDerivAt
    have h2 : HasFDerivAt (fun u => H (e u)) (0 : Plane →L[ℝ] ℝ) u :=
      (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq (by
        filter_upwards [rb1_isOpen_openUnitDisk.mem_nhds hu] with z hz
        exact heS ⟨z, rb1_openUnitDisk_subset hz, rfl⟩)
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L a) (h1.unique h2)
    simpa [g] using this
  have hlim : Tendsto (fun r : ℝ => g (r • circlePoint s)) (𝓝[<] 1) (𝓝 (g (circlePoint s))) := by
    have : Continuous fun r : ℝ => g (r • circlePoint s) := hg.comp (by fun_prop)
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine (hg0 _ ?_).symm
  have h : circlePoint s 0 ^ 2 + circlePoint s 1 ^ 2 = 1 := bppp_circle_mem s
  show (r • circlePoint s) 0 ^ 2 + (r • circlePoint s) 1 ^ 2 < 1
  simp only [Pi.smul_apply, smul_eq_mul]
  have : (r * circlePoint s 0) ^ 2 + (r * circlePoint s 1) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * h
  rw [this]; nlinarith [hr.1, hr.2]

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution {H : R4 → ℝ}
    (hH : ContDiff ℝ ∞ H) {e : Plane → R4} (he : ContDiff ℝ ∞ e)
    (heS : e '' closedUnitDisk ⊆ energySurface H) (s : ℝ) (a : Plane) :
    fderiv ℝ H (e (circlePoint s)) (fderiv ℝ e (circlePoint s) a) = 0 :=
  HryniewiczCriterion.bppm_tangent hH he heS s a

end

open HryniewiczCriterion
open scoped ContDiff

/-- If a smooth map `e` sends the closed unit disk into the level `S = H⁻¹(1)`, then at every boundary
point of the disk the range of `De` lies in `ker dH`. -/
theorem HryniewiczCriterion.fderiv_apply_fderiv_eq_zero_of_image_closedUnitDisk {H : R4 → ℝ}
    (hH : ContDiff ℝ ∞ H) {e : Plane → R4} (he : ContDiff ℝ ∞ e)
    (heS : e '' closedUnitDisk ⊆ energySurface H) (s : ℝ) (a : Plane) :
    fderiv ℝ H (e (circlePoint s)) (fderiv ℝ e (circlePoint s) a) = 0 := by
  first
  | exact _root_.solution hH he heS s a
  | (apply _root_.solution <;> assumption)
