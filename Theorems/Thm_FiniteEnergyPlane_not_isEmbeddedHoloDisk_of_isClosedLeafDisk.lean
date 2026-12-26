import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendsto_disk_round
import Theorems.Thm_FiniteEnergyPlane_exists_local_disk_family
import Theorems.Thm_FiniteEnergyPlane_exists_leafLabel_of_isClosedLeafDisk
import Theorems.Thm_FiniteEnergyPlane_exists_outward_of_disjoint_graphs
import Theorems.Thm_FiniteEnergyPlane_exists_reparam_of_isClosedLeafDisk
import Theorems.Thm_FiniteEnergyPlane_tendsto_of_tendsto_comp_of_injOn_isCompact
import Theorems.Thm_FiniteEnergyPlane_injOn_Ico_of_hasLoopWind_one
import Theorems.Thm_FiniteEnergyPlane_exists_strictMono_lift_of_hasLoopWind_one
import Theorems.Thm_FiniteEnergyPlane_exists_mobius_eq_three_points
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_comp_mobius_of_compatible

section


open Set Filter Topology Metric
open scoped ContDiff Real

-- ===== BR2 =====

/-!
# Bridge 2: the round level is strictly star-shaped
-/


namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

private lemma roundH_smul (r : ℝ) (y : FiniteEnergyPlane.V 1) : roundH (r • y) = r ^ 2 * roundH y := by
  simp only [roundH, FiniteEnergyPlane.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma roundH_def (y : FiniteEnergyPlane.V 1) : roundH y = ∑ k, y k * y k := rfl

private lemma roundH_nonneg (y : FiniteEnergyPlane.V 1) : 0 ≤ roundH y := by
  rw [roundH_def]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)

private lemma roundH_pos {y : FiniteEnergyPlane.V 1} (hy : y ≠ 0) : 0 < roundH y := by
  rcases (roundH_nonneg y).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy
    rw [roundH_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 h.symm
    ext k; simpa using h0 k (Finset.mem_univ _)

private lemma roundH_contDiff : ContDiff ℝ ∞ roundH := by
  unfold roundH FiniteEnergyPlane.dot
  exact ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ k)

/-- **The round sphere is a strictly star-shaped level.** -/
private theorem roundH_starShaped : FiniteEnergyPlane.IsStrictlyStarShapedLevel roundH := by
  refine ⟨roundH_contDiff, fun u hu => ?_, fun x hx => ?_⟩
  · have hN := roundH_pos hu
    have hs := Real.sqrt_pos.2 hN
    refine ⟨(Real.sqrt (roundH u))⁻¹, ⟨by positivity, ?_⟩, ?_⟩
    · rw [roundH_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rintro r ⟨hr, h⟩
      rw [roundH_smul] at h
      have ha : (r * Real.sqrt (roundH u)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact h
      have hpos : 0 < r * Real.sqrt (roundH u) := mul_pos hr hs
      have h1 : r * Real.sqrt (roundH u) = 1 := by nlinarith
      exact eq_inv_of_mul_eq_one_left h1
  · have hd : DifferentiableAt ℝ roundH x := (roundH_contDiff.differentiable (by simp)) x
    have hl : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (fderiv ℝ roundH x x) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun t : ℝ => roundH (x + t • x)) = fun t => (1 + t) ^ 2 * roundH x := by
      funext t; rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], roundH_smul]
    have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (2 * roundH x) 0 := by
      rw [e]
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (roundH x)
      exact this.congr_deriv (by simp)
    rw [h1.unique h2, show roundH x = 1 from hx]; norm_num

end

end Bridge

-- ===== HD1 =====

/-!
# Holomorphic disks in the round sphere, part 1: the standard complex structure

For the round level `roundH y = |y|²` and the constant structure `roundJ = j0`:
* the radial projection is `y / |y|` and the Reeb field is `2 j0 x`;
* the symplectization structure `J̃` equals `j0` on `ℂ² ∖ 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma j0_apply_one (v : V 1) : j0 v = ![-v 1, v 0, -v 3, v 2] := by
  ext k; fin_cases k <;> rfl

private lemma j0_j0 (v : V 1) : j0 (j0 v) = -v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_add (u v : V 1) : j0 (u + v) = j0 u + j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma j0_smul (c : ℝ) (v : V 1) : j0 (c • v) = c • j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_neg (v : V 1) : j0 (-v) = -j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_sub (u v : V 1) : j0 (u - v) = j0 u - j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma dot_four (u v : V 1) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  show (∑ x : Fin 4, _) = _
  simp [Fin.sum_univ_four]

private lemma roundJ_apply (y v : V 1) : roundJ y v = j0 v := by
  ext k; fin_cases k <;> simp [roundJ, j0_apply_one]

private lemma roundH_eq (y : V 1) : roundH y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [roundH, dot_four]; ring

/-! ### The radial projection -/

private lemma scaleToS_round {y : V 1} (hy : y ≠ 0) :
    0 < scaleToS roundH y ∧ roundH (scaleToS roundH y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ roundH (r • y) = 1 := (Bridge.roundH_starShaped.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma proj_round_mem {y : V 1} (hy : y ≠ 0) : roundH (proj roundH y) = 1 :=
  (scaleToS_round hy).2

private lemma dot_j0_j0 (u v : V 1) : dot (j0 u) (j0 v) = dot u v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma roundH_line (x v : V 1) (t : ℝ) :
    roundH (x + t • v) = roundH x + 2 * t * dot x v + t ^ 2 * roundH v := by
  rw [roundH_eq, roundH_eq, roundH_eq, dot_four]; simp; ring

private lemma fderiv_roundH (x v : V 1) : fderiv ℝ roundH x v = 2 * dot x v := by
  have hd : DifferentiableAt ℝ roundH x := (Bridge.roundH_contDiff.differentiable (by simp)) x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (fderiv ℝ roundH x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (2 * dot x v) 0 := by
    have e : (fun t : ℝ => roundH (x + t • v)) =
        fun t => roundH x + 2 * t * dot x v + t ^ 2 * roundH v := funext (roundH_line x v)
    rw [e]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dot x v)).const_add (roundH x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (roundH v))
    exact this.congr_deriv (by simp)
  exact h1.unique h2

/-- The gradient of the round Hamiltonian. -/
private lemma grad_round (x : V 1) : grad roundH x = (2 : ℝ) • x := by
  ext k
  rw [grad, fderiv_roundH, dot_four]
  fin_cases k <;> simp

private lemma liouville_smul_right (x v : V 1) (c : ℝ) : liouville x (c • v) = c * liouville x v := by
  rw [liouville, liouville, omega0, omega0, dot_four, dot_four]; simp; ring

private lemma liouville_j0 (x : V 1) : liouville x (j0 x) = roundH x / 2 := by
  rw [liouville, omega0, roundH, dot_j0_j0]

private lemma reeb_round {x : V 1} (hx : roundH x = 1) : reeb roundH x = (2 : ℝ) • j0 x := by
  have hl : liouville x (hamVF roundH x) = 1 := by
    rw [hamVF, grad_round, j0_smul, liouville_smul_right, liouville_j0, hx]; norm_num
  rw [reeb, hl, hamVF, grad_round, j0_smul, inv_one, one_smul]

/-- **The symplectization structure of the round sphere is `j0`.** -/
private theorem jtilde_round {y : V 1} (hy : y ≠ 0) : Jtilde roundH roundJ y = roundJ y := by
  obtain ⟨hr, hx⟩ := scaleToS_round hy
  have hp : proj roundH y = scaleToS roundH y • y := rfl
  ext1 v
  simp only [Jtilde, hp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, roundJ_apply]
  generalize scaleToS roundH y = r at hr hx ⊢
  rw [reeb_round hx]
  simp only [j0_sub, j0_smul, j0_j0]
  have hr0 : r ≠ 0 := hr.ne'
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, j0_smul]
  field_simp
  ring

end

end FiniteEnergyPlane

-- ===== HD2 =====

/-!
# Holomorphic disks in the round sphere, part 2: compatibility and unitary frames

* `roundJ` is a compatible complex structure on the contact planes of the round sphere.
* For `c ∈ S³`, the unitary map `Uc c (w₁, w₂) = w₁ v + w₂ c` (with `v = (-w̄₂(c), w̄₁(c))`) sends
  `p₀ = (0,0,1,0)` to `c`, commutes with `j0`, preserves the norm and the Liouville form.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma dot_comm' (u v : V 1) : dot u v = dot v u := by rw [dot_four, dot_four]; ring

private lemma dot_j0_right (u v : V 1) : dot u (j0 v) = -dot (j0 u) v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma omega0_apply (u v : V 1) : omega0 u v = dot (j0 u) v := rfl

private lemma isInXi_round {x v : V 1} :
    IsInXi roundH x v ↔ dot (j0 x) v = 0 ∧ dot x v = 0 := by
  unfold IsInXi liouville
  rw [fderiv_roundH, omega0_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

private lemma roundJ_contDiff : ContDiff ℝ ∞ roundJ := contDiff_const

private lemma dot_self_pos {v : V 1} (hv : v ≠ 0) : 0 < dot v v := by
  have := Bridge.roundH_pos hv; exact this

/-- **`roundJ` is a compatible complex structure on `ξ`.** -/
private theorem roundJ_compatible : IsCompatibleXiStructure roundH roundJ := by
  refine ⟨roundJ_contDiff, fun x _ v w hv hw => ?_⟩
  rw [isInXi_round] at hv hw
  simp only [roundJ_apply]
  refine ⟨?_, j0_j0 v, fun hv0 => ?_, ?_⟩
  · rw [isInXi_round, dot_j0_j0, dot_j0_right]; exact ⟨hv.2, by rw [hv.1]; ring⟩
  · rw [omega0_apply, dot_j0_j0]; exact dot_self_pos hv0
  · rw [omega0_apply, omega0_apply, dot_four, dot_four]; simp [j0_apply_one]; ring

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma pd_isOpen (Γ : Finset ℂ) : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  isOpen_ball.sdiff Γ.finite_toSet.isClosed

private lemma pd_sub (Γ : Set ℂ) : ball (0 : ℂ) 1 \ Γ ⊆ closedBall 0 1 \ Γ :=
  Set.sdiff_subset_sdiff_left ball_subset_closedBall

private lemma pd_isPathConnected_ball_diff (Γ : Set ℂ) (hΓ : Γ.Countable) :
    IsPathConnected (ball (0 : ℂ) 1 \ Γ) := by
  set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) with hh
  set ψ : ℂ → ℂ := fun x => (h x : ℂ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp h.continuous
  have hψinj : Function.Injective ψ := fun x y hxy => h.injective (Subtype.ext hxy)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hG := (hΓ.preimage hψinj).isPathConnected_compl_of_one_lt_rank hrank
  have himg : ψ '' (ψ ⁻¹' Γ)ᶜ = ball (0 : ℂ) 1 \ Γ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(h x).2, hx⟩
    · rintro ⟨hy, hyΓ⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ψ (h.symm ⟨y, hy⟩) ∉ Γ
        simp only [hψ, Homeomorph.apply_symm_apply]; exact hyΓ
      · simp only [hψ, Homeomorph.apply_symm_apply]
  rw [← himg]
  exact hG.image hψc

private lemma pd_loop_norm (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

private lemma pd_loop_mem {Γ : Finset ℂ} (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (t : ℝ) :
    ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
  refine ⟨by rw [mem_closedBall_zero_iff, pd_loop_norm], fun h => ?_⟩
  have := mem_ball_zero_iff.1 (hΓ h)
  rw [pd_loop_norm] at this; exact lt_irrefl _ this

private lemma pd_loop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))

private lemma pd_loop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  unfold ccwLoop
  rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma pd_loop_surj {z : ℂ} (hz : ‖z‖ = 1) : ccwLoop 1 (Complex.arg z / (2 * π)) = z := by
  unfold ccwLoop
  have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    congr 1; field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

/-- On the open disk the two notions of `C^∞_loc` convergence agree. -/
private lemma pd_interior {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) :
    JHolomorphic.TendstoCInftyLocOn f g (ball 0 1 \ N) := by
  intro K hK hKc m
  have key : ∀ (F : ℂ → V 1), ∀ z ∈ K, iteratedFDerivWithin ℝ m F (closedBall 0 1) z =
      iteratedFDeriv ℝ m F z := by
    intro F z hz
    have h1 : (closedBall (0 : ℂ) 1) =ᶠ[𝓝 z] (Set.univ : Set ℂ) :=
      eventuallyEq_univ.2 (closedBall_mem_nhds_of_mem (hK hz).1)
    rw [iteratedFDerivWithin_congr_set h1, iteratedFDerivWithin_univ]
  exact ((h K (hK.trans (pd_sub N)) hKc m).congr
    (Eventually.of_forall fun ν z hz => key _ z hz)).congr_right fun z hz => key _ z hz

/-- `C⁰` part of the convergence, as distances. -/
private lemma pd_unif {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N K : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) (hK : K ⊆ closedBall 0 1 \ N)
    (hKc : IsCompact K) : TendstoUniformlyOn f g atTop K := by
  have h0 := h K hK hKc 0
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with n hn z hz
  have := hn z hz
  simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp, LinearIsometryEquiv.dist_map]
    using this

private lemma pd_pointwise {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) {z : ℂ} (hz : z ∈ closedBall 0 1 \ N) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
  (pd_unif h (Set.singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
    (Set.mem_singleton z)


/-- Pointwise convergence and convergence of first derivatives. -/
private theorem pd_conv_pointwise {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {z : X} (hz : z ∈ O) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) ∧
      Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ g z)) := by
  have hsub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 hz
  have h0 := (hc {z} hsub isCompact_singleton 0).tendsto_at (Set.mem_singleton z)
  have h1 := (hc {z} hsub isCompact_singleton 1).tendsto_at (Set.mem_singleton z)
  constructor
  · have := (continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _ |>.comp h0
    simpa [Function.comp_def] using this
  · have := (continuousMultilinearCurryFin1 ℝ X Y).continuous.tendsto _ |>.comp h1
    have e : ∀ F : X → Y, continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 F z) =
        fderiv ℝ F z := by
      intro F; ext v; simp [iteratedFDeriv_one_apply]
    simpa [Function.comp_def, e] using this


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-! ### Values of a holomorphic disk in the round case -/

/-- The complex linear functional with real part `dot q`. -/
private noncomputable def lamR (q : V 1) : V 1 →L[ℝ] ℝ :=
  ∑ k, (q k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) k

private lemma lamR_apply (q v : V 1) : lamR q v = dot q v := by
  simp [lamR, dot]

private noncomputable def lamC (q : V 1) : V 1 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (lamR q) -
    Complex.I • (Complex.ofRealCLM.comp ((lamR q).comp (roundJ 0)))

private lemma lamC_apply (q v : V 1) : lamC q v = (dot q v : ℂ) - Complex.I * (dot q (j0 v) : ℂ) := by
  simp [lamC, lamR_apply, roundJ_apply]

private lemma lamC_re (q v : V 1) : (lamC q v).re = dot q v := by
  rw [lamC_apply]; simp

private lemma lamC_j0 (q v : V 1) : lamC q (j0 v) = Complex.I * lamC q v := by
  have h : dot q (-v) = -dot q v := by rw [dot_four, dot_four]; simp; ring
  rw [lamC_apply, lamC_apply, j0_j0, h]
  push_cast
  linear_combination (dot q (j0 v) : ℂ) * Complex.I_mul_I

private lemma round_diff (q : V 1) {u : ℂ → V 1} (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) :
    DifferentiableOn ℂ (fun z => lamC q (u z)) (ball 0 1) := by
  intro z hz
  obtain ⟨hd, hb⟩ := hhol z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [differentiableAt_complex_iff_differentiableAt_real]
  have hf : HasFDerivAt (fun z => lamC q (u z)) ((lamC q).comp (fderiv ℝ u z)) z :=
    (lamC q).hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [JHolomorphic.dbarJ, jtilde_round (hne z (ball_subset_closedBall hz)), roundJ_apply] at hb
  have h1 : fderiv ℝ u z 1 = -j0 (fderiv ℝ u z Complex.I) := eq_neg_of_add_eq_zero_left hb
  rw [h1, map_neg, lamC_j0]
  linear_combination (lamC q (fderiv ℝ u z Complex.I)) * Complex.I_mul_I

private lemma round_dcl (q : V 1) {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) :
    DiffContOnCl ℂ (fun z => lamC q (u z)) (ball 0 1) := by
  refine ⟨round_diff q hne hhol, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact (lamC q).continuous.comp_continuousOn hs.continuousOn

/-- Minimum principle for `dot q ∘ u`. -/
private lemma round_min (q : V 1) {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (m : ℝ)
    (hm : ∀ z ∈ sphere (0 : ℂ) 1, m ≤ dot q (u z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ dot q (u z) := by
  intro z hz
  have hd : DiffContOnCl ℂ (fun z => Complex.exp (-(lamC q (u z)))) (ball 0 1) :=
    Complex.differentiable_exp.comp_diffContOnCl (round_dcl q hs hne hhol).neg
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (C := Real.exp (-m)) isBounded_ball hd
    (fun w hw => by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      rw [Complex.norm_exp, Complex.neg_re, lamC_re]
      exact Real.exp_le_exp.2 (neg_le_neg (hm w hw)))
    (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hz)
  rw [Complex.norm_exp, Complex.neg_re, lamC_re, Real.exp_le_exp] at h
  linarith

private lemma dot_single (k : Fin (2 * (1 + 1))) (s : ℝ) (v : V 1) :
    dot (Pi.single k s) v = s * v k := by
  simp [dot, Pi.single_apply]

private lemma round_bound {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ ≤ B) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B := by
  intro z hz
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun k => ?_
  have hk : ∀ w ∈ sphere (0 : ℂ) 1, |u w k| ≤ B := fun w hw =>
    (norm_le_pi_norm (u w) k).trans (hB w hw)
  have h1 := round_min (Pi.single k 1) hs hne hhol (-B)
    (fun w hw => by rw [dot_single, one_mul]; exact (abs_le.1 (hk w hw)).1) z hz
  have h2 := round_min (Pi.single k (-1)) hs hne hhol (-B)
    (fun w hw => by rw [dot_single]; linarith [(abs_le.1 (hk w hw)).2]) z hz
  rw [dot_single] at h1 h2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- Cauchy estimate. -/
private lemma round_cauchy {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ u z‖ * (1 - ‖z‖) ≤ 4 * B := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set r : ℝ := (1 - ‖z‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hsub : closedBall z r ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - z) z
    rw [sub_add_cancel] at this
    rw [hr] at hw; linarith
  have key : ∀ k, ∀ w : ℂ, |fderiv ℝ u z w k| ≤ 2 * B / r * ‖w‖ := by
    intro k w
    set q : V 1 := Pi.single k 1 with hq
    have hfd : DifferentiableAt ℂ (fun z => lamC q (u z)) z :=
      (round_diff q hne hhol).differentiableAt (isOpen_ball.mem_nhds hz)
    have hd : DiffContOnCl ℂ (fun z => lamC q (u z)) (ball z r) :=
      ((round_diff q hne hhol).mono hsub).diffContOnCl_ball Subset.rfl
    have hbd : ∀ w ∈ sphere z r, ‖lamC q (u w)‖ ≤ 2 * B := by
      intro w hw
      have hu := hB w (ball_subset_closedBall (hsub (sphere_subset_closedBall hw)))
      have h1 : |u w k| ≤ B := (norm_le_pi_norm (u w) k).trans hu
      have h2 : |j0 (u w) k| ≤ B := by
        have := fun i => (norm_le_pi_norm (u w) i).trans hu
        simp only [Real.norm_eq_abs] at this
        fin_cases k <;> simp only [j0_apply_one] <;> simp [abs_neg, this]
      rw [lamC_apply, hq, dot_single, dot_single, one_mul, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs]; linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd hbd
    have hud := (hhol z hz).1
    have hf : HasFDerivAt (fun z => lamC q (u z)) ((lamC q).comp (fderiv ℝ u z)) z :=
      (lamC q).hasFDerivAt.comp z hud.hasFDerivAt
    have hf2 := hfd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (hf.unique hf2)
    simp at he
    have h3 : fderiv ℝ u z w k = (lamC q (fderiv ℝ u z w)).re := by
      rw [lamC_re, hq, dot_single, one_mul]
    rw [h3, he]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h4 : ‖fderiv ℝ u z‖ ≤ 2 * B / r :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => key k w
  have h5 : 1 - ‖z‖ = 2 * r := by rw [hr]; ring
  rw [h5]
  calc ‖fderiv ℝ u z‖ * (2 * r) ≤ 2 * B / r * (2 * r) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 4 * B := by field_simp; ring

/-- `gradNorm` is controlled by the derivative on compact sets avoiding `0`. -/
private lemma gradNorm_le_mul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Q : Set (V 1)) (hQ : IsCompact Q) (hQ0 : (0 : V 1) ∉ Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ℂ → V 1) (z : ℂ), DifferentiableAt ℝ u z → u z ∈ Q →
      gradNorm H u z ≤ A * ‖fderiv ℝ u z‖ := by
  obtain ⟨-, hp, ha, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hQO : Q ⊆ {y : V 1 | y ≠ 0} := fun y hy h => hQ0 (h ▸ hy)
  obtain ⟨A₁, hA₁⟩ := hQ.exists_bound_of_continuousOn
    ((ha.continuousOn_fderiv_of_isOpen hO (by simp)).mono hQO)
  obtain ⟨A₂, hA₂⟩ := hQ.exists_bound_of_continuousOn
    ((hp.continuousOn_fderiv_of_isOpen hO (by simp)).mono hQO)
  refine ⟨max A₁ 0 + max A₂ 0, by positivity, fun u z hu hz => ?_⟩
  have h1 : HasFDerivAt (fun z => aCoord H (u z)) ((fderiv ℝ (aCoord H) (u z)).comp
      (fderiv ℝ u z)) z :=
    (((ha.contDiffAt (hO.mem_nhds (hQO hz))).differentiableAt (by simp)).hasFDerivAt).comp z
      hu.hasFDerivAt
  have h2 : HasFDerivAt (fun z => proj H (u z)) ((fderiv ℝ (proj H) (u z)).comp
      (fderiv ℝ u z)) z :=
    (((hp.contDiffAt (hO.mem_nhds (hQO hz))).differentiableAt (by simp)).hasFDerivAt).comp z
      hu.hasFDerivAt
  rw [gradNorm, h1.fderiv, h2.fderiv, add_mul]
  exact add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hA₁ _ hz).trans (le_max_left _ _)) (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hA₂ _ hz).trans (le_max_left _ _)) (norm_nonneg _)))

/-! ### Boundary loops -/

private lemma liouville_charField (e : ℂ → V 1) (z : ℂ) (a : ℝ) :
    liouville (e z) (fderiv ℝ e z (a • charField e z)) = 0 := by
  have h : a • charField e z = (a * liouville (e z) (dt e z)) • (1 : ℂ) +
      (a * -liouville (e z) (ds e z)) • Complex.I := by
    apply Complex.ext <;> simp [charField]
  have hadd : ∀ x v w : V 1, liouville x (v + w) = liouville x v + liouville x w := by
    intro x v w
    rw [liouville, liouville, liouville, omega0, omega0, omega0, dot_four, dot_four, dot_four]
    simp; ring
  rw [h, map_add, map_smul, map_smul, hadd, liouville_smul_right, liouville_smul_right]
  simp only [ds, dt]; ring

private lemma loop_mem_Omega (e : ℂ → V 1) (K Ω : Set ℂ)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (C : ℝ → ℂ) (hC : ContDiff ℝ 1 C) (hCK : ∀ s, C s ∈ K)
    (hpos : ∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) (s : ℝ) : C s ∈ Ω := by
  by_contra h
  obtain ⟨a, ha⟩ := htan C hCK (hC.differentiable (by simp)) s h
  have := hpos s
  rw [ha, liouville_charField] at this
  exact lt_irrefl _ this

private lemma loop_locInj (e : ℂ → V 1) (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ)
    (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (C : ℝ → ℂ) (hC : ContDiff ℝ 1 C) (hCΩ : ∀ s, C s ∈ Ω)
    (hpos : ∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) (t : ℝ) :
    ∃ ε > 0, InjOn (fun s => Θ (C s)) (ball t ε) := by
  have hcont : Continuous fun s => Θ (C s) := hΘ.continuousOn.comp_continuous hC.continuous hCΩ
  set a : ℝ → ℝ := fun s => g (C s) * liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s)) with ha
  have ha0 : ∀ s, 0 < a s := fun s => mul_pos (hΘ' _ (hCΩ s)).2.1 (hpos s)
  have hder : ∀ s, HasDerivAt (fun s => Θ (C s)) ((a s : ℂ) * Complex.I * Θ (C s)) s := by
    intro s
    have h1 : HasFDerivAt Θ (fderiv ℝ Θ (C s)) (C s) :=
      ((hΘ.contDiffAt (hΩ.mem_nhds (hCΩ s))).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s ((hC.differentiable (by simp)) s).hasDerivAt
    rwa [(hΘ' _ (hCΩ s)).2.2] at h2
  set b : ℂ := starRingEnd ℂ (Θ (C t)) with hb
  have hre : ∀ᶠ s in 𝓝 t, 0 < (b * Θ (C s)).re := by
    have hc : Continuous fun s => (b * Θ (C s)).re :=
      Complex.continuous_re.comp (continuous_const.mul hcont)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simp only
    rw [hb, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      (hΘ' _ (hCΩ t)).1]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hre
  refine ⟨ε, hε, ?_⟩
  have hder2 : ∀ s, HasDerivAt (fun s => (b * Θ (C s)).im) (a s * (b * Θ (C s)).re) s := by
    intro s
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hder s).const_mul b)
    refine h.congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [show b * ((a s : ℂ) * Complex.I * Θ (C s)) =
      (a s : ℂ) * (Complex.I * (b * Θ (C s))) by ring, Complex.im_ofReal_mul]
    simp
  have hmono : StrictMonoOn (fun s => (b * Θ (C s)).im) (ball t ε) := by
    refine strictMonoOn_of_deriv_pos (convex_ball t ε)
      (fun s _ => (hder2 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder2 s).deriv]
    exact mul_pos (ha0 s) (hball s (interior_subset hs))
  intro x hx y hy hxy
  exact hmono.injOn hx hy (by simp only at hxy ⊢; rw [hxy])

/-- Post-composition with a map continuous on an open neighbourhood of a compact set. -/
private lemma unif_comp_open {ι X : Type*} {l : Filter ι} {S : Set X} {f : ι → X → ℂ} {f₀ : X → ℂ}
    (h : TendstoUniformlyOn f f₀ l S) {Q Ω : Set ℂ} (hQ : IsCompact Q) (hΩ : IsOpen Ω)
    (hQΩ : Q ⊆ Ω) (hf₀ : ∀ x ∈ S, f₀ x ∈ Q) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ Ω) :
    TendstoUniformlyOn (fun i x => Θ (f i x)) (fun x => Θ (f₀ x)) l S := by
  obtain ⟨δ, hδ, hsub⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
  have hT : IsCompact (cthickening δ Q) := hQ.cthickening
  have hu := hT.uniformContinuousOn_of_continuous (hΘ.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hu ε hε
  filter_upwards [h (min η δ) (lt_min hη hδ)] with i hi x hx
  have hd := hi x hx
  refine hη' _ (self_subset_cthickening _ (hf₀ x hx)) _ ?_ (hd.trans_le (min_le_left _ _))
  exact mem_cthickening_of_dist_le _ (f₀ x) δ Q (hf₀ x hx)
    (by rw [dist_comm]; exact (hd.trans_le (min_le_right _ _)).le)

/-- Data of an embedded disk used repeatedly. -/
private lemma disk_data {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {K : Set ℂ}
    {u : ℂ → V 1} (hu : IsEmbeddedHoloDisk H J e z₀ K u) :
    ContDiffOn ℝ ∞ u (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) ∧
      ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂ := by
  obtain ⟨⟨-, hsm, hne, hhol, -, c, hbd⟩, hinj, -⟩ := hu
  simp only [Finset.coe_empty, sdiff_empty] at hsm hne hhol hinj
  refine ⟨hsm, hne, hhol, fun z hz => ?_, 0, by simp, 1 / 2,
    by simp [mem_ball_zero_iff]; norm_num, fun h => ?_⟩
  · rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    exact ⟨_, (hbd.1 _).1, (hbd.1 _).2.symm⟩
  · have := hinj (by simp) (by simp [mem_closedBall_zero_iff]; norm_num) h
    norm_num at this

end FiniteEnergyPlane

/-! Drafting check for stage 6.8: the family argument `F` of `FX8_glue.T_glue`, from item 12 and 6.7 item 8.
Connectors (hypotheses): `N` ball reparametrization of a compact part of `Ω`; `G` leaf label and leaf time on `Ω \ {z₀}`. -/
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- the round embedded holomorphic disks on `e` with loops in `A` -/
private abbrev RD (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ) (u : ℂ → V 1) : Prop :=
  IsEmbeddedHoloDisk roundH roundJ e z₀ A u

/-- a `C¹` family of such disks through `u`, injective in all variables -/
private def Fam (e : ℂ → V 1) (z₀ : ℂ) (Ω : Set ℂ) (u : ℂ → V 1) (ε : ℝ) (Φ : ℝ × ℂ → V 1) : Prop :=
  0 < ε ∧ ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
    (∀ τ ∈ Set.Ioo (-ε) ε, RD e z₀ Ω (fun z => Φ (τ, z))) ∧
    Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1)

/-- `Θ` leaf label, `h` leaf time, `K` the part of `closure Ω` not inside the first loop -/
private structure Polar (e : ℂ → V 1) (Ω : Set ℂ) (z₀ : ℂ) (Θ : ℂ → ℂ) (g h : ℂ → ℝ) (K : Set ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ Θ (Ω \ {z₀})
  label : ∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z
  time : ContinuousOn h (Ω \ {z₀})
  compact : IsCompact K
  subset : K ⊆ closure Ω
  notMem : z₀ ∉ K
  zero : ∀ z ∈ K, charField e z ≠ 0
  tangent : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω \ {z₀} →
      ∃ a : ℝ, deriv c t = a • charField e (c t)
  /-- boundary loops are positively transverse, so they miss the closed leaf -/
  loop_mem : ∀ u c, RD e z₀ K u → HasDiskBoundary e z₀ K u c → ∀ t, c t ∈ Ω
  degree : ∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
      HasLoopWind (fun t => Θ (c t)) 1
  /-- normalization by an automorphism of the closed disk -/
  norm : ∀ u c, RD e z₀ K u → HasDiskBoundary e z₀ K u c → ∀ t, Θ (c t) = 1 →
      ∃ u' c', RD e z₀ K u' ∧ HasDiskBoundary e z₀ K u' c' ∧ c' 0 = c t ∧
        Θ (c' (1 / 4)) = Complex.I ∧ Θ (c' (1 / 2)) = -1
  /-- a family moves strictly outwards on one side -/
  up : ∀ u c, RD e z₀ K u → HasDiskBoundary e z₀ K u c → Θ (c 0) = 1 →
      ∀ ε Φ, Fam e z₀ Ω u ε Φ → ∃ τ ∈ Set.Ioo (-ε) ε, ∃ c', RD e z₀ K (fun z => Φ (τ, z)) ∧
        HasDiskBoundary e z₀ K (fun z => Φ (τ, z)) c' ∧ ∃ t, Θ (c' t) = 1 ∧ h (c 0) < h (c' t)

private theorem F_glue
    (N : ∀ (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (K : Set ℂ),
      IsEmbeddedDisk roundH e r → IsClosedLeafDisk e r σ T Ω z₀ → IsCompact K → K ⊆ Ω →
      ∃ (ψ : ℂ → ℂ) (w₀ : ℂ) (R s : ℝ), s < R ∧ IsEmbeddedDisk roundH (e ∘ ψ) R ∧
        HasNicelyEllipticPoint (e ∘ ψ) w₀ R ∧
        (∀ u, RD e z₀ K u → RD (e ∘ ψ) w₀ (ball 0 s) u) ∧
        ∀ u, RD (e ∘ ψ) w₀ (ball 0 s) u → RD e z₀ Ω u)
    (G : ∀ (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (u : ℂ → V 1),
      IsEmbeddedDisk roundH e r → IsClosedLeafDisk e r σ T Ω z₀ → RD e z₀ Ω u →
      ∃ Θ g h K, Polar e Ω z₀ Θ g h K ∧ RD e z₀ K u)
    (hround : IsStrictlyStarShapedLevel roundH) (hJ : IsCompatibleXiStructure roundH roundJ)
    (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (p : V 1) (W : Set ℂ)
    (u₀ : ℂ → V 1) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀)
    (hp : ∀ z ∈ closure Ω, 0 < dot p (e z)) (hW : W ⊆ Ω) (hu₀ : RD e z₀ W u₀) : False := by
  have mono : ∀ {A B : Set ℂ} {u : ℂ → V 1}, A ⊆ B → RD e z₀ A u → RD e z₀ B u := by
    rintro A B u hAB ⟨⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩, h₈⟩
    exact ⟨⟨h₁, h₂, h₃, h₄, h₅, c, fun t => ⟨hAB (h₆ t).1, (h₆ t).2⟩, h₇⟩, h₈⟩
  obtain ⟨Θ, g, h, K, P, hu₀K⟩ := G e r σ T Ω z₀ u₀ he hD (mono hW hu₀)
  have hΩo : IsOpen (Ω \ {z₀}) := hD.2.1.sdiff isClosed_singleton
  have hcl : closure Ω ⊆ ball 0 r := hD.2.2.2.1
  -- loops of disks lie in `Ω \ {z₀}`
  have hmem : ∀ u c, RD e z₀ K u → HasDiskBoundary e z₀ K u c → ∀ t, c t ∈ Ω \ {z₀} :=
    fun u c hu hc t => ⟨P.loop_mem u c hu hc t, fun h => P.notMem (h ▸ (hc.1 t).1)⟩
  -- the heights reached at `Θ = 1`
  let A : Set ℝ := {a | ∃ u c, RD e z₀ K u ∧ HasDiskBoundary e z₀ K u c ∧
    (Θ (c 0) = 1 ∧ Θ (c (1 / 4)) = Complex.I ∧ Θ (c (1 / 2)) = -1) ∧ h (c 0) = a}
  have mkA : ∀ u c, RD e z₀ K u → HasDiskBoundary e z₀ K u c → ∀ t, Θ (c t) = 1 → h (c t) ∈ A := by
    intro u c hu hc t ht
    obtain ⟨u', c', h1, h2, h3, h4, h5⟩ := P.norm u c hu hc t ht
    exact ⟨u', c', h1, h2, ⟨h3 ▸ ht, h4, h5⟩, by rw [h3]⟩
  -- (1) the set has no maximum
  have noMax : ∀ a ∈ A, ∃ b ∈ A, a < b := by
    rintro a ⟨u, c, hu, hc, hΘ, rfl⟩
    have hcK : IsCompact (Set.range c) := by
      have hcont : Continuous c := by
        have := hc.2.1.add (continuous_const (y := z₀))
        exact this.congr fun t => sub_add_cancel _ _
      have hperc : Function.Periodic c 1 := fun t => by
        have := hc.2.2.1 t
        simpa using this
      rw [← hperc.image_Icc one_pos 0]
      exact isCompact_Icc.image hcont
    have hcΩ : Set.range c ⊆ Ω := by
      rintro _ ⟨t, rfl⟩
      exact (hmem u c hu hc t).1
    have huc : RD e z₀ (Set.range c) u :=
      ⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.1, hu.1.2.2.2.2.1, c,
        fun t => ⟨⟨t, rfl⟩, (hc.1 t).2⟩, hc.2⟩, hu.2⟩
    obtain ⟨ψ, w₀, R, s, hsR, hψ, hw₀, hto, hfrom⟩ := N e r σ T Ω z₀ _ he hD hcK hcΩ
    obtain ⟨ε, hε, Φ, f1, f2, f3, f4, -, -⟩ := exists_local_disk_family roundH hround roundJ hJ
      (e ∘ ψ) R hψ w₀ s hsR hw₀ u (hto u huc) 1 le_rfl
    obtain ⟨τ, -, c', k1, k2, t, k3, k4⟩ := P.up u c hu hc hΘ.1 ε Φ
      ⟨hε, f1, f2, fun τ hτ => hfrom _ (f3 τ hτ), f4⟩
    exact ⟨_, mkA _ c' k1 k2 t k3, k4⟩
  -- (2) compactness: a sequence of heights in `A` has a subsequence converging to a height in `A`
  have comp : ∀ a : ℕ → ℝ, (∀ ν, a ν ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b ∈ A,
      Tendsto (fun ν => a (φ ν)) atTop (𝓝 b) := by
    intro a ha
    choose u c hu hc hΘ hh using ha
    obtain ⟨φ, hφ, v, hconv, hv⟩ := exists_subseq_tendsto_disk_round e r he K P.compact
      (P.subset.trans hcl) P.zero p (fun z hz => hp z (P.subset hz)) z₀ P.notMem (Ω \ {z₀}) hΩo
      ((Set.sdiff_subset.trans subset_closure).trans hcl) Θ g P.smooth P.label P.tangent
      1 Complex.I (-1) (by intro H; simpa using congrArg Complex.re H)
      (by intro H; simpa using congrArg Complex.re H)
      (by intro H; have := congrArg Complex.re H; norm_num at this)
      u c hu hc (fun ν => P.degree _ (fun t => (hmem _ _ (hu ν) (hc ν) t).1) (hc ν).2) hΘ
    obtain ⟨⟨v1, v2, v3, v4, v5, cv, v6, v7⟩, v8⟩ := id hv
    have hvK : RD e z₀ K v := mono Set.inter_subset_left hv
    have hcv : HasDiskBoundary e z₀ K v cv := ⟨fun t => ⟨(v6 t).1.1, (v6 t).2⟩, v7⟩
    -- convergence of the loops, pointwise
    have hloop : ∀ t, Tendsto (fun ν => c (φ ν) t) atTop (𝓝 (cv t)) := by
      intro t
      have hsph : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
        have : ‖ccwLoop 1 t‖ = 1 := by
          simp only [ccwLoop, Complex.ofReal_one, one_mul]
          exact Complex.norm_exp_ofReal_mul_I _
        simp [this]
      have h0 := hconv {ccwLoop 1 t} (by simpa using hsph) isCompact_singleton 0
      have h1 : Tendsto (fun ν => u (φ ν) (ccwLoop 1 t)) atTop (𝓝 (v (ccwLoop 1 t))) := by
        have h2 := h0.tendsto_at (Set.mem_singleton _)
        have h3 : Tendsto (fun ν => iteratedFDerivWithin ℝ 0 (u (φ ν)) (closedBall 0 1) (ccwLoop 1 t)
            (0 : Fin 0 → ℂ)) atTop
            (𝓝 (iteratedFDerivWithin ℝ 0 v (closedBall 0 1) (ccwLoop 1 t) (0 : Fin 0 → ℂ))) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) (V 1) 0).continuous.tendsto _).comp h2
        simpa only [iteratedFDerivWithin_zero_apply] using h3
      have h4 : Tendsto (fun ν => e (c (φ ν) t)) atTop (𝓝 (e (cv t))) := by
        rw [← (v6 t).2]
        refine h1.congr fun ν => ((hc (φ ν)).1 t).2
      -- `e` is an embedding on the compact set `K`
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨w, hw, ms, hms, hlim⟩ := P.compact.tendsto_subseq
        (x := fun n => c (φ (ns n)) t) (fun n => ((hc _).1 t).1)
      refine ⟨ms, ?_⟩
      have h5 : Tendsto (fun n => e (c (φ (ns (ms n))) t)) atTop (𝓝 (e w)) :=
        (he.1.continuous.tendsto w).comp hlim
      have h6 : Tendsto (fun n => e (c (φ (ns (ms n))) t)) atTop (𝓝 (e (cv t))) :=
        h4.comp (hns.comp hms.tendsto_atTop)
      have h7 : w = cv t := he.2.2.2.1 (hcl (P.subset hw)) (hcl (P.subset (v6 t).1.1))
        (tendsto_nhds_unique h5 h6)
      exact h7 ▸ hlim
    have hΘv : ∀ t θ, (∀ ν, Θ (c ν t) = θ) → Θ (cv t) = θ := by
      intro t θ hθ
      have h1 := ((P.smooth.continuousOn.continuousAt (hΩo.mem_nhds (v6 t).1.2)).tendsto).comp (hloop t)
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun ν => (hθ (φ ν)).symm)
    refine ⟨φ, hφ, h (cv 0), ⟨v, cv, hvK, hcv, ⟨hΘv 0 _ fun ν => (hΘ ν).1,
      hΘv _ _ fun ν => (hΘ ν).2.1, hΘv _ _ fun ν => (hΘ ν).2.2⟩, rfl⟩, ?_⟩
    have h1 := ((P.time.continuousAt (hΩo.mem_nhds (v6 0).1.2)).tendsto).comp (hloop 0)
    exact h1.congr fun ν => hh (φ ν)
  -- (3) `A` is nonempty
  have hne : A.Nonempty := by
    obtain ⟨⟨-, -, -, -, -, c, hc⟩, -⟩ := id hu₀K
    have hdeg := P.degree c (fun t => (hmem _ _ hu₀K hc t).1) hc.2
    obtain ⟨hcont, hper, hne0, θ, hθ, hθe, hθ1⟩ := hdeg
    -- the angle runs over an interval of length `2π`, so it meets `2πℤ`
    have hθ1' : θ 1 = θ 0 + 2 * π := by simp at hθ1; linarith
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) * (2 * π) ∈ Set.Icc (θ 0) (θ 1) := by
      refine ⟨⌈θ 0 / (2 * π)⌉, ?_, ?_⟩
      · exact (div_le_iff₀ Real.two_pi_pos).1 (Int.le_ceil _)
      · have := (Int.ceil_lt_add_one (θ 0 / (2 * π))).le
        calc (⌈θ 0 / (2 * π)⌉ : ℝ) * (2 * π) ≤ (θ 0 / (2 * π) + 1) * (2 * π) :=
              mul_le_mul_of_nonneg_right this Real.two_pi_pos.le
          _ = θ 1 := by rw [hθ1']; field_simp
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hθ.continuousOn hm
    refine ⟨_, mkA _ c hu₀K hc t ?_⟩
    have hn := (P.label _ (hmem _ _ hu₀K hc t)).1
    have h1 := hθe t
    simp only [hn, ht, Complex.ofReal_one, one_mul] at h1
    rw [h1]
    refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
    push_cast
    ring
  -- (4) conclusion
  by_cases hb : BddAbove A
  · obtain ⟨a, -, ha, haA⟩ := exists_seq_tendsto_sSup hne hb
    obtain ⟨φ, hφ, b, hbA, hlim⟩ := comp a haA
    have hbs : b = sSup A := tendsto_nhds_unique hlim (ha.comp hφ.tendsto_atTop)
    obtain ⟨d, hd, hlt⟩ := noMax b hbA
    exact absurd (le_csSup hb hd) (by rw [← hbs]; exact not_le.2 hlt)
  · have : ∀ n : ℕ, ∃ a ∈ A, (n : ℝ) < a := fun n => by
      by_contra hcon
      push Not at hcon
      exact hb ⟨n, fun a ha => hcon a ha⟩
    choose a haA han using this
    obtain ⟨φ, hφ, b, -, hlim⟩ := comp a haA
    have hinf : Tendsto (fun ν => a (φ ν)) atTop atTop :=
      tendsto_atTop_mono (fun ν => (han (φ ν)).le)
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop hinf b hlim

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal Real

section
variable {e : ℂ → V 1} {r : ℝ} {Ω : Set ℂ} {z₀ : ℂ} {Θ : ℂ → ℂ} {g h : ℂ → ℝ}

private lemma ncg_loop (he : IsEmbeddedDisk roundH e r) (hΩ : IsOpen Ω) (hcl : closure Ω ⊆ ball 0 r)
    (hs : ContDiffOn ℝ ∞ Θ (Ω \ {z₀}))
    (hl : ∀ z ∈ Ω \ {z₀}, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
        ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (hdeg : ∀ c : ℝ → ℂ, (∀ t, c t ∈ Ω) → HasLoopWind (fun t => c t - z₀) 1 →
        HasLoopWind (fun t => Θ (c t)) 1)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t))
    {A : Set ℂ} (hA : A ⊆ closure Ω) {u : ℂ → V 1} (hu : RD e z₀ A u) {c : ℝ → ℂ}
    (hc : HasDiskBoundary e z₀ A u c) :
    (∀ t, c t ∈ Ω \ {z₀}) ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t, θ (t + 1) = θ t + 1) ∧
      ∀ t, Θ (c t) = ccwLoop 1 (θ t) := by
  have hKc : IsCompact (closure Ω) := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
    (hcl.trans ball_subset_closedBall)
  obtain ⟨h1, h2, h3, h4, h5⟩ := disk_data hu
  obtain ⟨C, hC1, -, hCK, -, hpos, huniq⟩ := exists_transverse_boundary_curve roundH Bridge.roundH_starShaped
    roundJ roundJ_compatible e r he (closure Ω) hKc hcl u h1 h2 h3 (fun z hz => image_mono hA (h4 z hz)) h5
  obtain rfl : c = C := huniq c fun t => ⟨hA (hc.1 t).1, (hc.1 t).2⟩
  have hcΩ : ∀ t, c t ∈ Ω := loop_mem_Omega e (closure Ω) Ω htan c hC1 hCK hpos
  have hcΩ' : ∀ t, c t ∈ Ω \ {z₀} := fun t => ⟨hcΩ t, sub_ne_zero.1 (hc.2.2.2.1 t)⟩
  have hw := hdeg c hcΩ hc.2
  have hn : ∀ t, ‖Θ (c t)‖ = 1 := fun t => (hl _ (hcΩ' t)).1
  exact ⟨hcΩ', exists_strictMono_lift_of_hasLoopWind_one _ hw hn (injOn_Ico_of_hasLoopWind_one _ hw hn
    fun t => loop_locInj e (Ω \ {z₀}) (hΩ.sdiff isClosed_singleton) Θ g hs hl c hC1 hcΩ' hpos t)⟩

/-- the lift is onto, already over one period -/
private lemma ncg_surj {θ : ℝ → ℝ} (hθc : Continuous θ) (hθ1 : ∀ t, θ (t + 1) = θ t + 1) (t₀ x : ℝ) :
    ∃ t ∈ Icc t₀ (t₀ + 1), ∃ n : ℤ, θ t = x + n := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x + n ∈ Icc (θ t₀) (θ (t₀ + 1)) := by
    refine ⟨⌈θ t₀ - x⌉, ?_, ?_⟩
    · linarith [Int.le_ceil (θ t₀ - x)]
    · rw [hθ1]; linarith [Int.ceil_lt_add_one (θ t₀ - x)]
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + 1) hθc.continuousOn hn
  exact ⟨t, ht, n, h⟩

private lemma ncg_ccw_int (x : ℝ) (n : ℤ) : ccwLoop 1 (x + n) = ccwLoop 1 x := by
  unfold ccwLoop
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  push_cast; ring

private lemma ncg_ccw_inj {x y : ℝ} (h : ccwLoop 1 x = ccwLoop 1 y) : ∃ n : ℤ, x = y + n := by
  unfold ccwLoop at h
  rw [Complex.ofReal_one, one_mul, one_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp at h1
  have h2 : 2 * π * (x - (y + n)) = 0 := by linear_combination h1
  have h3 := (mul_eq_zero.1 h2).resolve_left Real.two_pi_pos.ne'
  linarith

private lemma ncg_hit {c : ℝ → ℂ} {θ : ℝ → ℝ} (hθc : Continuous θ) (hθ1 : ∀ t, θ (t + 1) = θ t + 1)
    (hθ : ∀ t, Θ (c t) = ccwLoop 1 (θ t)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ s ∈ Icc (0 : ℝ) 1, Θ (c s) = ζ := by
  obtain ⟨t, ht, n, h⟩ := ncg_surj hθc hθ1 0 (Complex.arg ζ / (2 * π))
  rw [zero_add] at ht
  exact ⟨t, ht, by rw [hθ, h, ncg_ccw_int, pd_loop_surj hζ]⟩

private lemma ncg_inj {c : ℝ → ℂ} {θ : ℝ → ℝ} (hcp : Function.Periodic c 1) (hθm : StrictMono θ)
    (hθ1 : ∀ t, θ (t + 1) = θ t + 1) (hθ : ∀ t, Θ (c t) = ccwLoop 1 (θ t)) {s s' : ℝ}
    (h : Θ (c s) = Θ (c s')) : c s = c s' := by
  rw [hθ, hθ] at h
  obtain ⟨n, hn⟩ := ncg_ccw_inj h
  have h1 : Function.Periodic (fun t => θ t - t) 1 := fun t => by simp only; rw [hθ1]; ring
  have h2 : θ (s' + n) = θ s' + n := by
    have := h1.int_mul n s'
    simp only [mul_one] at this
    linarith
  rw [← h2] at hn
  have h3 := hcp.int_mul n s'
  rw [mul_one] at h3
  rw [hθm.injective hn, h3]

/-- normalization at three points -/
private lemma ncg_norm (he : IsEmbeddedDisk roundH e r) (hcl : closure Ω ⊆ ball 0 r)
    {A : Set ℂ} (hA : A ⊆ closure Ω) {u : ℂ → V 1} (hu : RD e z₀ A u) {c : ℝ → ℂ}
    (hc : HasDiskBoundary e z₀ A u c) {θ : ℝ → ℝ} (hθc : Continuous θ) (hθm : StrictMono θ)
    (hθ1 : ∀ t, θ (t + 1) = θ t + 1) (hθ : ∀ t, Θ (c t) = ccwLoop 1 (θ t)) (t : ℝ) (ht : Θ (c t) = 1) :
    ∃ u' c', RD e z₀ A u' ∧ HasDiskBoundary e z₀ A u' c' ∧ c' 0 = c t ∧
        Θ (c' (1 / 4)) = Complex.I ∧ Θ (c' (1 / 2)) = -1 := by
  have hq0 : ccwLoop 1 0 = 1 := by simp [ccwLoop]
  have hq1 : ccwLoop 1 (1 / 4) = Complex.I := by
    rw [ccwLoop, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]
    push_cast; rw [Complex.exp_pi_div_two_mul_I]; simp
  have hq2 : ccwLoop 1 (1 / 2) = -1 := by
    rw [ccwLoop, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]; simp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ t = 0 + n := ncg_ccw_inj (by rw [← hθ, ht, hq0])
  rw [zero_add] at hn
  have hiv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ s, θ s = θ t + x := by
    intro x hx0 hx1
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : t ≤ t + 1) hθc.continuousOn
      (show θ t + x ∈ Icc (θ t) (θ (t + 1)) by rw [hθ1]; constructor <;> linarith)
    exact ⟨s, hs⟩
  obtain ⟨t₂, ht₂⟩ := hiv (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨t₃, ht₃⟩ := hiv (1 / 2) (by norm_num) (by norm_num)
  have h12 : t < t₂ := hθm.lt_iff_lt.1 (by rw [ht₂]; linarith)
  have h23 : t₂ < t₃ := hθm.lt_iff_lt.1 (by rw [ht₂, ht₃]; linarith)
  have h31 : t₃ < t + 1 := hθm.lt_iff_lt.1 (by rw [hθ1, ht₃]; linarith)
  obtain ⟨a, α, ha, hφ1, hφ2, hφ3⟩ := exists_mobius_eq_three_points t t₂ t₃ h12 h23 h31
  obtain ⟨hwφ, -⟩ := isEmbeddedHoloDisk_comp_mobius_of_compatible roundH Bridge.roundH_starShaped roundJ
    roundJ_compatible e z₀ A u hu a ha α
  obtain ⟨c', hc'⟩ := id hwφ.1.2.2.2.2.2
  have key : ∀ s t : ℝ, Complex.exp (α * Complex.I) *
      ((ccwLoop 1 s - a) / (1 - (starRingEnd ℂ) a * ccwLoop 1 s)) = ccwLoop 1 t → c' s = c t := by
    intro s t hφ
    refine he.2.2.2.1 (hcl (hA (hc'.1 s).1)) (hcl (hA (hc.1 t).1)) ?_
    rw [← (hc'.1 s).2, ← (hc.1 t).2, ← hφ]
  have hint : ∀ x : ℝ, ccwLoop 1 (θ t + x) = ccwLoop 1 x := fun x => by
    rw [hn, add_comm]; exact ncg_ccw_int x n
  refine ⟨_, c', hwφ, hc', key 0 t (by rw [hq0]; exact hφ1), ?_, ?_⟩
  · rw [key (1 / 4) t₂ (by rw [hq1]; exact hφ2), hθ, ht₂, hint, hq1]
  · rw [key (1 / 2) t₃ (by rw [hq2]; exact hφ3), hθ, ht₃, hint, hq2]

end

/-- the connector `G` -/
private theorem ncl_G (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (u₀ : ℂ → V 1)
    (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀) (hu₀ : RD e z₀ Ω u₀) :
    ∃ Θ g h K, Polar e Ω z₀ Θ g h K ∧ RD e z₀ K u₀ := by
  obtain ⟨Θ, g, h, hs, hh, hl, hΘh, hdeg, hK, hzero, htan⟩ := exists_leafLabel_of_isClosedLeafDisk e r σ T Ω z₀ he.1 hD
  have hΩ := hD.2.1
  have hcl := hD.2.2.2.1
  have hz₀ := hD.2.2.2.2.2.1
  have hso : Ω ⊆ closure Ω := subset_closure
  have hKc : IsCompact (closure Ω) := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
    (hcl.trans ball_subset_closedBall)
  have loop := @ncg_loop e r Ω z₀ Θ g he hΩ hcl hs hl hdeg htan
  have ccont : ∀ (c : ℝ → ℂ), HasLoopWind (fun t => c t - z₀) 1 → Continuous c ∧ Function.Periodic c 1 :=
    fun c hw => ⟨(hw.1.add (continuous_const (y := z₀))).congr fun t => by simp,
      fun t => by have := hw.2.1 t; simpa using this⟩
  -- the level
  obtain ⟨c₀, hc₀⟩ := id hu₀.1.2.2.2.2.2
  obtain ⟨hc₀Ω, -⟩ := loop hso hu₀ hc₀
  obtain ⟨hc₀c, hc₀p⟩ := ccont c₀ hc₀.2
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (hh.comp_continuous hc₀c hc₀Ω).continuousOn
  obtain ⟨K, hKs, hKK, hKz, hKm⟩ := hK (h (c₀ t₀))
  have hmin' : ∀ t, h (c₀ t₀) ≤ h (c₀ t) := by
    intro t
    obtain ⟨y, hy, hy'⟩ := hc₀p.exists_mem_Ico₀ one_pos t
    rw [hy']; exact hmin ⟨hy.1, hy.2.le⟩
  refine ⟨Θ, g, h, K, ⟨hs, hl, hh, hKK, hKs, hKz, fun z hz h0 => hKz (hzero z (hKs hz) h0 ▸ hz), ?_, ?_, hdeg,
    ?_, ?_⟩, ⟨⟨hu₀.1.1, hu₀.1.2.1, hu₀.1.2.2.1, hu₀.1.2.2.2.1, hu₀.1.2.2.2.2.1, c₀, fun t =>
      ⟨(hKm _ (hc₀Ω t)).2 (hmin' t), (hc₀.1 t).2⟩, hc₀.2⟩, hu₀.2⟩⟩
  · intro c hcK hcd t ht
    refine htan c (fun t => hKs (hcK t)) hcd t fun h1 => ht ⟨h1, fun h2 => hKz ?_⟩
    rw [← (h2 : c t = z₀)]; exact hcK t
  · intro u c hu hc t
    exact ((loop hKs hu hc).1 t).1
  · intro u c hu hc t ht
    obtain ⟨-, θ, h1, h2, h3, h4⟩ := loop hKs hu hc
    exact ncg_norm he hcl hKs hu hc h1 h2 h3 h4 t ht
  · intro u c hu hc hc0 ε F ⟨hε, f1, f2, f3, f4⟩
    -- the loops of the family
    have hex : ∀ τ, ∃ c' : ℝ → ℂ, (∀ t, c' t ∈ closure Ω) ∧
        (τ ∈ Ioo (-ε) ε → HasDiskBoundary e z₀ Ω (fun z => F (τ, z)) c') := by
      intro τ
      by_cases hτ : τ ∈ Ioo (-ε) ε
      · obtain ⟨c', hc'⟩ := id (f3 τ hτ).1.2.2.2.2.2
        exact ⟨c', fun t => hso (hc'.1 t).1, fun _ => hc'⟩
      · exact ⟨fun _ => z₀, fun _ => hso hz₀, fun h => absurd h hτ⟩
    choose C hCcl hC using hex
    have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
    have hsph : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t => by
      rw [mem_closedBall_zero_iff, pd_loop_norm]
    have hinj : InjOn e (closure Ω) := he.2.2.2.1.mono hcl
    have hCc : ContinuousOn (fun q : ℝ × ℝ => C q.1 q.2) (Ioo (-ε) ε ×ˢ univ) := by
      intro q hq
      refine tendsto_of_tendsto_comp_of_injOn_isCompact hKc (f := e) he.1.continuous.continuousOn hinj
        (w := fun q : ℝ × ℝ => C q.1 q.2) (fun q => hCcl q.1 q.2) (hCcl q.1 q.2) ?_
      have h1 : ContinuousOn (fun q : ℝ × ℝ => F (q.1, ccwLoop 1 q.2)) (Ioo (-ε) ε ×ˢ univ) :=
        f1.continuousOn.comp (continuous_fst.prodMk (pd_loop_contDiff.continuous.comp
          continuous_snd)).continuousOn fun q hq => ⟨hq.1, hsph _⟩
      have h2 := h1 q hq
      have h3 : F (q.1, ccwLoop 1 q.2) = e (C q.1 q.2) := ((hC q.1 hq.1).1 q.2).2
      rw [ContinuousWithinAt, h3] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp using ((hC p.1 hp.1).1 p.2).2
    have hlp : ∀ τ ∈ Ioo (-ε) ε, (∀ t, C τ t ∈ Ω \ {z₀}) ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧
        (∀ t, θ (t + 1) = θ t + 1) ∧ ∀ t, Θ (C τ t) = ccwLoop 1 (θ t) := fun τ hτ =>
      loop hso (f3 τ hτ) (hC τ hτ)
    have hC0 : ∀ t, C 0 t = c t := fun t => by
      refine hinj (hCcl 0 t) (hKs (hc.1 t).1) ?_
      rw [← ((hC 0 h0ε).1 t).2, ← (hc.1 t).2]; exact f2 _ (hsph t)
    obtain ⟨τ, hτ, hout⟩ := exists_outward_of_disjoint_graphs ε hε C hCc (Ω \ {z₀}) (fun τ hτ => (hlp τ hτ).1) Θ h hs.continuousOn hh hΘh
      (fun τ hτ ζ hζ => by
        obtain ⟨-, θ, h1, h2, h3, h4⟩ := hlp τ hτ
        exact ncg_hit h1 h3 h4 hζ)
      (fun τ hτ s s' hss => by
        obtain ⟨-, θ, h1, h2, h3, h4⟩ := hlp τ hτ
        exact ncg_inj (ccont _ (hC τ hτ).2).2 h2 h3 h4 hss)
      (fun τ hτ τ' hτ' s s' hss => by
        have h1 : F (τ, ccwLoop 1 s) = F (τ', ccwLoop 1 s') := by
          have a1 := ((hC τ hτ).1 s).2
          have a2 := ((hC τ' hτ').1 s').2
          simp only at a1 a2
          rw [a1, a2, hss]
        exact congrArg Prod.fst (f4 ⟨hτ, hsph s⟩ ⟨hτ', hsph s'⟩ h1))
    obtain ⟨hcΩ, θ, h1, h2, h3, h4⟩ := loop hKs hu hc
    obtain ⟨hτΩ, θ', k1, k2, k3, k4⟩ := hlp τ hτ
    have hCK : ∀ s, C τ s ∈ K := by
      intro s
      have hn := (hl _ (hτΩ s)).1
      obtain ⟨s', -, hs'⟩ := ncg_hit h1 h3 h4 hn
      have h5 := hout s s' hn (by rw [hC0, hs'])
      rw [hC0] at h5
      exact (hKm _ (hτΩ s)).2 (((hKm _ (hcΩ s')).1 (hc.1 s').1).trans h5.le)
    have hbd : HasDiskBoundary e z₀ K (fun z => F (τ, z)) (C τ) :=
      ⟨fun t => ⟨hCK t, ((hC τ hτ).1 t).2⟩, (hC τ hτ).2⟩
    obtain ⟨t, -, ht⟩ := ncg_hit k1 k3 k4 (ζ := 1) (by simp)
    refine ⟨τ, hτ, C τ, ⟨⟨(f3 τ hτ).1.1, (f3 τ hτ).1.2.1, (f3 τ hτ).1.2.2.1, (f3 τ hτ).1.2.2.2.1,
      (f3 τ hτ).1.2.2.2.2.1, C τ, hbd⟩, (f3 τ hτ).2⟩, hbd, t, ht, ?_⟩
    have := hout t 0 (by rw [ht]; simp) (by rw [ht, hC0, hc0])
    rwa [hC0] at this

private theorem ncl_F (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (p : V 1) (u : ℂ → V 1) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀)
    (hp : ∀ z ∈ closure Ω, 0 < dot p (e z)) : ¬ IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := fun hu =>
  F_glue exists_reparam_of_isClosedLeafDisk ncl_G Bridge.roundH_starShaped roundJ_compatible e r σ T Ω z₀ p Ω u he
    hD hp subset_rfl hu

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (p : V 1) (u : ℂ → V 1) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀)
    (hp : ∀ z ∈ closure Ω, 0 < dot p (e z)) : ¬ IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u :=
  ncl_F e r σ T Ω z₀ p u he hD hp

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let `e` embed the disk of radius `r` into the round sphere, and let a closed leaf bound the domain `Ω ∋ z₀`, as in `IsClosedLeafDisk`, such that `e(closure Ω)` lies in an open
half-space not containing the origin. Then no embedded holomorphic disk has a boundary loop in `e(Ω)` that winds once around `e z₀`. -/
theorem not_isEmbeddedHoloDisk_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (p : V 1) (u : ℂ → V 1) (he : IsEmbeddedDisk roundH e r) (hD : IsClosedLeafDisk e r σ T Ω z₀)
    (hp : ∀ z ∈ closure Ω, 0 < dot p (e z)) : ¬ IsEmbeddedHoloDisk roundH roundJ e z₀ Ω u := by
  first
  | exact _root_.solution e r σ T Ω z₀ p u he hD hp
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
