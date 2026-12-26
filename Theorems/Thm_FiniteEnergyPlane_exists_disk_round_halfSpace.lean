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
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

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

/-! ### complex coordinates on `V 1` -/

private noncomputable def nr1 : V 1 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) 1).smulRight Complex.I
private noncomputable def nr2 : V 1 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) 2).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) 3).smulRight Complex.I
private noncomputable def nrJ : ℂ × ℂ →L[ℝ] V 1 := ContinuousLinearMap.pi fun k : Fin (2 * (1 + 1)) =>
  (![Complex.reCLM.comp (.fst ℝ ℂ ℂ), Complex.imCLM.comp (.fst ℝ ℂ ℂ), Complex.reCLM.comp (.snd ℝ ℂ ℂ),
    Complex.imCLM.comp (.snd ℝ ℂ ℂ)] : Fin 4 → (ℂ × ℂ →L[ℝ] ℝ)) k

private lemma nr1_apply (x : V 1) : nr1 x = ⟨x 0, x 1⟩ := by apply Complex.ext <;> simp [nr1]
private lemma nr2_apply (x : V 1) : nr2 x = ⟨x 2, x 3⟩ := by apply Complex.ext <;> simp [nr2]
private lemma nrJ_apply (q : ℂ × ℂ) : nrJ q = ![q.1.re, q.1.im, q.2.re, q.2.im] := by
  funext k
  change Fin 4 at k
  fin_cases k <;> rfl
private lemma nr1_J (q : ℂ × ℂ) : nr1 (nrJ q) = q.1 := by rw [nrJ_apply, nr1_apply]; rfl
private lemma nr2_J (q : ℂ × ℂ) : nr2 (nrJ q) = q.2 := by rw [nrJ_apply, nr2_apply]; rfl
private lemma nr_ext {x y : V 1} (h1 : nr1 x = nr1 y) (h2 : nr2 x = nr2 y) : x = y := by
  rw [nr1_apply, nr1_apply] at h1
  rw [nr2_apply, nr2_apply] at h2
  have a := congrArg Complex.re h1
  have b := congrArg Complex.im h1
  have c := congrArg Complex.re h2
  have d := congrArg Complex.im h2
  funext k
  change Fin 4 at k
  fin_cases k
  exacts [a, b, c, d]
private lemma nr_dot (x : V 1) : dot x x = Complex.normSq (nr1 x) + Complex.normSq (nr2 x) := by
  rw [dot_four, nr1_apply, nr2_apply, Complex.normSq_mk, Complex.normSq_mk]; ring
private lemma nr_liou (x v : V 1) : liouville x v =
    ((starRingEnd ℂ (nr1 x) * nr1 v).im + (starRingEnd ℂ (nr2 x) * nr2 v).im) / 2 := by
  rw [liouville, omega0, dot_four, j0_apply_one, nr1_apply, nr1_apply, nr2_apply, nr2_apply]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  simp
  ring

/-! ### algebra of the ball automorphism -/

private lemma nr_alg (a c n dn : ℝ) (hc : c ^ 2 = 1 - a ^ 2) (w1 w2 d1 d2 : ℂ)
    (hn : Complex.normSq w1 + Complex.normSq w2 = n ^ 2) (hD : (n : ℂ) + a * w1 ≠ 0) :
    (starRingEnd ℂ ((w1 + a * n) / (n + a * w1)) *
        (((d1 + a * dn) * (n + a * w1) - (w1 + a * n) * (dn + a * d1)) / (n + a * w1) ^ 2)).im +
      (starRingEnd ℂ ((c * w2) / (n + a * w1)) *
        ((c * d2 * (n + a * w1) - c * w2 * (dn + a * d1)) / (n + a * w1) ^ 2)).im =
      (1 - a ^ 2) / Complex.normSq (n + a * w1) *
        ((starRingEnd ℂ w1 * d1).im + (starRingEnd ℂ w2 * d2).im) := by
  set D : ℂ := n + a * w1 with hDd
  have hD' : starRingEnd ℂ D ≠ 0 := by simpa using hD
  have hN : starRingEnd ℂ (w1 + a * n) * (w1 + a * n) + starRingEnd ℂ (c * w2) * (c * w2) =
      starRingEnd ℂ D * D := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add]
    congr 1
    rw [Complex.normSq_apply, Complex.normSq_apply] at hn
    simp only [Complex.normSq_apply, hDd, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (w2.re * w2.re + w2.im * w2.im) * hc + (1 - a ^ 2) * hn
  have key : starRingEnd ℂ ((w1 + a * n) / D) *
        (((d1 + a * dn) * D - (w1 + a * n) * (dn + a * d1)) / D ^ 2) +
      starRingEnd ℂ ((c * w2) / D) * ((c * d2 * D - c * w2 * (dn + a * d1)) / D ^ 2) =
      (starRingEnd ℂ (w1 + a * n) * (d1 + a * dn) + starRingEnd ℂ (c * w2) * (c * d2) -
        starRingEnd ℂ D * (dn + a * d1)) / (Complex.normSq D : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_div₀, map_div₀]
    have : (starRingEnd ℂ (w1 + a * n) * (d1 + a * dn) + starRingEnd ℂ (c * w2) * (c * d2) -
        starRingEnd ℂ D * (dn + a * d1)) * D =
        (starRingEnd ℂ (w1 + a * n) * (d1 + a * dn) + starRingEnd ℂ (c * w2) * (c * d2)) * D -
        (starRingEnd ℂ (w1 + a * n) * (w1 + a * n) + starRingEnd ℂ (c * w2) * (c * w2)) * (dn + a * d1) := by
      rw [hN]; ring
    generalize starRingEnd ℂ (w1 + a * n) = A1 at *
    generalize starRingEnd ℂ (c * w2) = A2 at *
    generalize starRingEnd ℂ D = E at *
    generalize (dn + a * d1 : ℂ) = dD at *
    field_simp
    linear_combination -this
  rw [← Complex.add_im, key, Complex.div_ofReal_im, div_mul_eq_mul_div]
  congr 1
  simp only [hDd, map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_im]
  linear_combination (w2.re * d2.im - w2.im * d2.re) * hc

private lemma nr_alg0 (a n dn : ℝ) (ha : 1 - a ^ 2 ≠ 0) (w1 d1 : ℂ)
    (h : (d1 + a * dn) * (n + a * w1) - (w1 + a * n) * (dn + a * d1) = 0) :
    (n : ℂ) * d1 = dn * w1 := by
  have h1 : ((1 - a ^ 2 : ℝ) : ℂ) * ((n : ℂ) * d1 - dn * w1) = 0 := by
    push_cast; linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 ha))

private lemma nr_alg1 (a c n dn : ℝ) (hc : c ≠ 0) (w1 w2 d1 d2 : ℂ) (hD : (n : ℂ) + a * w1 ≠ 0)
    (h1 : (n : ℂ) * d1 = dn * w1)
    (h : c * d2 * (n + a * w1) - c * w2 * (dn + a * d1) = 0) : (n : ℂ) * d2 = dn * w2 := by
  have h2 : (c : ℂ) * (n + a * w1) * ((n : ℂ) * d2 - dn * w2) = 0 := by
    linear_combination (n : ℂ) * h + c * w2 * a * h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hc) hD))

/-- the half-space estimate -/
private lemma nr_half (κ n x y : ℝ) (hn : 0 < n) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hxy : x ^ 2 + y ^ 2 ≤ n ^ 2)
    (hx : (-1 + κ) * n ≤ x) :
    (n + (1 - κ ^ 2 / 8) * x) ^ 2 + ((1 - κ ^ 2 / 8) * y) ^ 2 <
      2 * ((x + (1 - κ ^ 2 / 8) * n) * (n + (1 - κ ^ 2 / 8) * x) + (1 - κ ^ 2 / 8) * y ^ 2) := by
  set ε := κ ^ 2 / 8 with hε
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 8 := by rw [hε]; linarith
  have h1 : (κ * n) ^ 2 ≤ (n + x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hxn : |x| ≤ n := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hn.le
  have hx1 := (abs_le.1 hxn)
  have h2 : 2 * ((x + (1 - ε) * n) * (n + (1 - ε) * x) + (1 - ε) * y ^ 2) -
      ((n + (1 - ε) * x) ^ 2 + ((1 - ε) * y) ^ 2) =
      (n + x) ^ 2 + y ^ 2 - 2 * ε * (n * x + n ^ 2) + ε ^ 2 * (2 * n * x - (x ^ 2 + y ^ 2)) := by ring
  have h3 : n * x + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
  have h4 : -(3 * n ^ 2) ≤ 2 * n * x - (x ^ 2 + y ^ 2) := by nlinarith
  have h5 : 2 * ε * (n * x + n ^ 2) ≤ 4 * ε * n ^ 2 := by nlinarith
  have h6 : -(3 * ε ^ 2 * n ^ 2) ≤ ε ^ 2 * (2 * n * x - (x ^ 2 + y ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg ε); linarith
  have h7 : (κ * n) ^ 2 = 8 * ε * n ^ 2 := by rw [hε]; ring
  have h8 : 0 < n ^ 2 := by positivity
  have h9 : 3 * ε ^ 2 * n ^ 2 ≤ ε * n ^ 2 := by
    have : 3 * ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_right this h8.le
  have h10 : 0 < ε * n ^ 2 := by positivity
  nlinarith [sq_nonneg y]

/-! ### the map on `V 1 \ {0}` -/

section
variable (p1 p2 : ℂ) (a c : ℝ)

private noncomputable def nrR1 : V 1 →L[ℝ] ℂ :=
  -((ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ p1)).comp nr1 +
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ p2)).comp nr2)
private noncomputable def nrR2 : V 1 →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ p1).comp nr2 - (ContinuousLinearMap.mul ℝ ℂ p2).comp nr1
private noncomputable def nrn (x : V 1) : ℝ := √(dot x x)

private lemma nrR1_apply (x : V 1) : nrR1 p1 p2 x = -(starRingEnd ℂ p1 * nr1 x + starRingEnd ℂ p2 * nr2 x) := by
  simp [nrR1]
private lemma nrR2_apply (x : V 1) : nrR2 p1 p2 x = p1 * nr2 x - p2 * nr1 x := by simp [nrR2]

private noncomputable def nrP (x : V 1) : V 1 :=
  nrJ ((nrR1 p1 p2 x + a * nrn x) / (nrn x + a * nrR1 p1 p2 x),
    (c * nrR2 p1 p2 x) / (nrn x + a * nrR1 p1 p2 x))

variable {p1 p2 a c}

private lemma nrn_pos {x : V 1} (hx : x ≠ 0) : 0 < nrn x := Real.sqrt_pos.2 (dot_self_pos hx)
private lemma nrn_sq (x : V 1) : nrn x ^ 2 = dot x x := by
  refine Real.sq_sqrt ?_
  rw [nr_dot]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private lemma nrR_herm (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (x v : V 1) :
    starRingEnd ℂ (nrR1 p1 p2 x) * nrR1 p1 p2 v + starRingEnd ℂ (nrR2 p1 p2 x) * nrR2 p1 p2 v =
      starRingEnd ℂ (nr1 x) * nr1 v + starRingEnd ℂ (nr2 x) * nr2 v := by
  have h : starRingEnd ℂ p1 * p1 + starRingEnd ℂ p2 * p2 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add, hp,
      Complex.ofReal_one]
  rw [nrR1_apply, nrR1_apply, nrR2_apply, nrR2_apply]
  simp only [map_neg, map_add, map_sub, map_mul, Complex.conj_conj]
  linear_combination (starRingEnd ℂ (nr1 x) * nr1 v + starRingEnd ℂ (nr2 x) * nr2 v) * h

private lemma nrR_norm (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (x : V 1) :
    Complex.normSq (nrR1 p1 p2 x) + Complex.normSq (nrR2 p1 p2 x) = nrn x ^ 2 := by
  have h := nrR_herm hp x x
  simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add] at h
  rw [Complex.ofReal_injective h, nrn_sq, nr_dot]

private lemma nrR_ext (hp : Complex.normSq p1 + Complex.normSq p2 = 1) {x y : V 1}
    (h1 : nrR1 p1 p2 x = nrR1 p1 p2 y) (h2 : nrR2 p1 p2 x = nrR2 p1 p2 y) : x = y := by
  have h := nrR_norm hp (x - y)
  rw [(nrR1 p1 p2).map_sub, (nrR2 p1 p2).map_sub, h1, h2, sub_self, sub_self, Complex.normSq_zero, add_zero, nrn_sq] at h
  by_contra hne
  exact (dot_self_pos (sub_ne_zero.2 hne)).ne h

private lemma nrD_ne (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) {x : V 1} (hx : x ≠ 0) :
    ((nrn x : ℝ) : ℂ) + a * nrR1 p1 p2 x ≠ 0 := by
  intro h
  have h1 := nrn_pos hx
  have h2 : ‖nrR1 p1 p2 x‖ ≤ nrn x := by
    refine le_of_sq_le_sq ?_ h1.le
    rw [← Complex.normSq_eq_norm_sq, ← nrR_norm hp x]
    linarith [Complex.normSq_nonneg (nrR2 p1 p2 x)]
  have h3 : ‖((nrn x : ℝ) : ℂ)‖ = |a| * ‖nrR1 p1 p2 x‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1] at h3
  nlinarith [abs_nonneg a, norm_nonneg (nrR1 p1 p2 x)]

private lemma nrn_hasFDerivAt {x : V 1} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ nrn x := by
  have h : ContDiff ℝ ∞ fun x : V 1 => dot x x := Bridge.roundH_contDiff
  exact h.contDiffAt.sqrt (dot_self_pos hx).ne'

private lemma nrP_contDiffAt (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) {x : V 1}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (nrP p1 p2 a c) x := by
  have hn : ContDiffAt ℝ ∞ (fun x => ((nrn x : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (nrn_hasFDerivAt hx)
  have h1 : ContDiffAt ℝ ∞ (fun x => nrR1 p1 p2 x) x := (nrR1 p1 p2).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x => nrR2 p1 p2 x) x := (nrR2 p1 p2).contDiff.contDiffAt
  have hD := hn.add (contDiffAt_const (c := (a : ℂ)) |>.mul h1)
  have hI := hD.inv (nrD_ne hp ha hx)
  have key := nrJ.contDiff.contDiffAt.comp x
    (((h1.add (contDiffAt_const (c := (a : ℂ)) |>.mul hn)).mul hI).prodMk
      ((contDiffAt_const (c := (c : ℂ)) |>.mul h2).mul hI))
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [nrP, div_eq_mul_inv, Function.comp]
  rfl

private lemma nrP_fderiv (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) {x : V 1}
    (hx : x ≠ 0) (v : V 1) : ∃ dn : ℝ, fderiv ℝ (nrP p1 p2 a c) x v =
      nrJ (((nrR1 p1 p2 v + a * dn) * (nrn x + a * nrR1 p1 p2 x) -
          (nrR1 p1 p2 x + a * nrn x) * (dn + a * nrR1 p1 p2 v)) / (nrn x + a * nrR1 p1 p2 x) ^ 2,
        (c * nrR2 p1 p2 v * (nrn x + a * nrR1 p1 p2 x) -
          c * nrR2 p1 p2 x * (dn + a * nrR1 p1 p2 v)) / (nrn x + a * nrR1 p1 p2 x) ^ 2) := by
  set L : ℝ → V 1 := fun t => x + t • v with hL
  have hL' : HasDerivAt L v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rw [one_smul] at this
    exact this
  have hL0 : L 0 = x := by simp [hL]
  have hP := ((nrP_contDiffAt (c := c) hp ha hx).differentiableAt (by simp)).hasFDerivAt
  have hn := ((nrn_hasFDerivAt hx).differentiableAt (by simp)).hasFDerivAt
  rw [← hL0] at hP hn
  have h1 := hP.comp_hasDerivAt (0 : ℝ) hL'
  have h2 := hn.comp_hasDerivAt (0 : ℝ) hL'
  refine ⟨fderiv ℝ nrn (L 0) v, ?_⟩
  have n1 : HasDerivAt (fun t => ((nrn (L t) : ℝ) : ℂ)) ((fderiv ℝ nrn (L 0) v : ℝ) : ℂ) 0 := h2.ofReal_comp
  have r1 : HasDerivAt (fun t => nrR1 p1 p2 (L t)) (nrR1 p1 p2 v) 0 :=
    (nrR1 p1 p2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL'
  have r2 : HasDerivAt (fun t => nrR2 p1 p2 (L t)) (nrR2 p1 p2 v) 0 :=
    (nrR2 p1 p2).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL'
  have hD := n1.add (r1.const_mul (a : ℂ))
  have hne : ((nrn (L 0) : ℝ) : ℂ) + a * nrR1 p1 p2 (L 0) ≠ 0 := by rw [hL0]; exact nrD_ne hp ha hx
  have q1 := (r1.add (n1.const_mul (a : ℂ))).div hD hne
  have q2 := (r2.const_mul (c : ℂ)).div hD hne
  have h3 := nrJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (q1.prodMk q2)
  have h4 := h1.unique h3
  rw [hL0] at h4 ⊢
  simpa only [hL0, Pi.add_apply] using h4

private lemma nrP_dot (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) (hc : c ^ 2 = 1 - a ^ 2)
    {x : V 1} (hx : x ≠ 0) : dot (nrP p1 p2 a c x) (nrP p1 p2 a c x) = 1 := by
  have hD := nrD_ne hp ha hx
  have hn := nrR_norm hp x
  rw [nr_dot, nrP, nr1_J, nr2_J, Complex.normSq_div, Complex.normSq_div, ← add_div,
    div_eq_one_iff_eq (fun h => hD (Complex.normSq_eq_zero.1 h))]
  rw [Complex.normSq_apply, Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ((nrR2 p1 p2 x).re * (nrR2 p1 p2 x).re + (nrR2 p1 p2 x).im * (nrR2 p1 p2 x).im) * hc +
    (1 - a ^ 2) * hn

private lemma nrP_liou (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) (hc : c ^ 2 = 1 - a ^ 2)
    {x : V 1} (hx : x ≠ 0) (v : V 1) : liouville (nrP p1 p2 a c x) (fderiv ℝ (nrP p1 p2 a c) x v) =
      (1 - a ^ 2) / Complex.normSq (nrn x + a * nrR1 p1 p2 x) * liouville x v := by
  obtain ⟨dn, h⟩ := nrP_fderiv (c := c) hp ha hx v
  rw [h, nr_liou, nr_liou x v, ← Complex.add_im (starRingEnd ℂ (nr1 x) * _), ← nrR_herm hp x v, Complex.add_im,
    ← mul_div_assoc, ← nr_alg a c (nrn x) dn hc _ _ _ _ (nrR_norm hp x) (nrD_ne hp ha hx), nrP]
  simp only [nr1_J, nr2_J]

private lemma nrP_imm (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) (hc : c ^ 2 = 1 - a ^ 2)
    {x : V 1} (hx : x ≠ 0) (v : V 1) (h0 : fderiv ℝ (nrP p1 p2 a c) x v = 0) : ∃ t : ℝ, v = t • x := by
  obtain ⟨dn, h⟩ := nrP_fderiv (c := c) hp ha hx v
  have hD := nrD_ne hp ha hx
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; linarith
  rw [h0] at h
  have k1 := congrArg nr1 h
  have k2 := congrArg nr2 h
  rw [nr1_J, map_zero, eq_comm, div_eq_zero_iff] at k1
  rw [nr2_J, map_zero, eq_comm, div_eq_zero_iff] at k2
  have m1 := nr_alg0 a (nrn x) dn ha2.ne' _ _ (k1.resolve_right (pow_ne_zero 2 hD))
  have m2 := nr_alg1 a c (nrn x) dn hc0 _ _ _ _ hD m1 (k2.resolve_right (pow_ne_zero 2 hD))
  have hn := (nrn_pos hx).ne'
  refine ⟨(nrn x)⁻¹ * dn, ?_⟩
  have hn' : ((nrn x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  refine nrR_ext hp ?_ ?_
  · rw [map_smul, Complex.real_smul]; push_cast; field_simp; linear_combination m1
  · rw [map_smul, Complex.real_smul]; push_cast; field_simp; linear_combination m2

private lemma nrP_inj (hp : Complex.normSq p1 + Complex.normSq p2 = 1) (ha : |a| < 1) (hc : c ^ 2 = 1 - a ^ 2)
    {x y : V 1} (hx : x ≠ 0) (hy : y ≠ 0) (h : nrP p1 p2 a c x = nrP p1 p2 a c y) :
    ∃ t : ℝ, 0 < t ∧ x = t • y := by
  have hD := nrD_ne hp ha hx
  have hE := nrD_ne hp ha hy
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; linarith
  have k1 := congrArg nr1 h
  have k2 := congrArg nr2 h
  rw [nrP, nrP, nr1_J, nr1_J, div_eq_div_iff hD hE] at k1
  rw [nrP, nrP, nr2_J, nr2_J, div_eq_div_iff hD hE] at k2
  have ha3 : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha2.ne'
  have m1 : (nrn y : ℂ) * nrR1 p1 p2 x = nrn x * nrR1 p1 p2 y := by
    refine mul_left_cancel₀ ha3 ?_
    push_cast; linear_combination k1
  have m2 : (nrn y : ℂ) * nrR2 p1 p2 x = nrn x * nrR2 p1 p2 y := by
    refine mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc0) hD) ?_
    linear_combination (nrn x : ℂ) * k2 + c * nrR2 p1 p2 x * a * m1
  have hn' : ((nrn y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nrn_pos hy).ne'
  refine ⟨(nrn y)⁻¹ * nrn x, mul_pos (inv_pos.2 (nrn_pos hy)) (nrn_pos hx), nrR_ext hp ?_ ?_⟩
  · rw [map_smul, Complex.real_smul]; push_cast; field_simp; linear_combination m1
  · rw [map_smul, Complex.real_smul]; push_cast; field_simp; linear_combination m2

end

/-- the disk of item 9 -/
private theorem ncl_RS (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) :
    ∃ (e' : ℂ → V 1) (g : ℂ → ℝ) (p : V 1), IsEmbeddedDisk roundH e' r ∧
      ContDiffOn ℝ ∞ g (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z) ∧
      dot p p = 1 ∧ ∀ z ∈ ball (0 : ℂ) r, 1 / 2 < dot p (e' z) := by
  obtain ⟨hes, h1ρ, heS, heinj, heimm⟩ := he
  have hS0 : ∀ x : V 1, H x = 1 → x ≠ 0 := by
    rintro x hx rfl
    have := hH.2.2 0 hx
    simp at this
  have he0 : ∀ z ∈ ball (0 : ℂ) ρ, e z ≠ 0 := fun z hz => hS0 _ (heS hz)
  -- a direction not met by the cone
  obtain ⟨Y, hY1, hY⟩ : ∃ Y : V 1, dot Y Y = 1 ∧ ∀ (s : ℝ) (z : ℂ), Y ≠ s • e z := by
    have hf : ContDiff ℝ 1 fun q : ℝ × ℂ => q.1 • e q.2 :=
      contDiff_fst.smul ((hes.of_le (by simp)).comp contDiff_snd)
    have hdim : Module.finrank ℝ (ℝ × ℂ) < Module.finrank ℝ (V 1) := by
      rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
      simp [V]
    obtain ⟨y, hy⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy ⟨(0, 0), by simp⟩
    have hn := nrn_pos hy0
    refine ⟨(nrn y)⁻¹ • y, ?_, fun s z h => hy ⟨(nrn y * s, z), ?_⟩⟩
    · have : dot ((nrn y)⁻¹ • y) ((nrn y)⁻¹ • y) = (nrn y)⁻¹ ^ 2 * dot y y := Bridge.roundH_smul _ _
      rw [this, ← nrn_sq]; field_simp
    · simp only
      rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set p1 := nr1 Y with hp1
  set p2 := nr2 Y with hp2
  have hp : Complex.normSq p1 + Complex.normSq p2 = 1 := by rw [← nr_dot, hY1]
  have hre : ∀ x, (nrR1 p1 p2 x).re = -dot Y x := by
    intro x
    rw [nrR1_apply, hp1, hp2, nr1_apply, nr1_apply, nr2_apply, nr2_apply, dot_four]
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hlt : ∀ z ∈ ball (0 : ℂ) ρ, dot Y (e z) < nrn (e z) := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have hn := nrn_pos (he0 z hz)
    have h2 : dot (e z - nrn (e z) • Y) (e z - nrn (e z) • Y) =
        dot (e z) (e z) - 2 * nrn (e z) * dot Y (e z) + nrn (e z) ^ 2 * dot Y Y := by
      simp only [dot_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hY1, ← nrn_sq (e z)] at h2
    have h3 : e z - nrn (e z) • Y = 0 := by
      by_contra h
      have := dot_self_pos h
      nlinarith
    refine hY (nrn (e z))⁻¹ z ?_
    rw [sub_eq_zero.1 h3, smul_smul]
    rw [← sub_eq_zero.1 h3, inv_mul_cancel₀ hn.ne', one_smul]
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hncont : ContinuousOn (fun z => nrn (e z)) (closedBall (0 : ℂ) r) := fun z hz =>
    ((nrn_hasFDerivAt (he0 z (hsub hz))).continuousAt.comp hes.continuous.continuousAt).continuousWithinAt
  have hdcont : Continuous fun z => dot Y (e z) := by
    have := (Complex.reCLM.continuous.comp ((nrR1 p1 p2).continuous.comp hes.continuous)).neg
    refine this.congr fun z => ?_
    change -(nrR1 p1 p2 (e z)).re = _
    rw [hre, neg_neg]
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ z ∈ closedBall (0 : ℂ) r,
      (-1 + κ) * nrn (e z) ≤ (nrR1 p1 p2 (e z)).re := by
    obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
      ⟨0, mem_closedBall_self (by linarith)⟩
      ((hncont.sub hdcont.continuousOn).div hncont fun z hz => (nrn_pos (he0 z (hsub hz))).ne')
    have hm := hlt z₁ (hsub hz₁)
    refine ⟨min 1 ((nrn (e z₁) - dot Y (e z₁)) / nrn (e z₁)),
      lt_min one_pos (div_pos (sub_pos.2 hm) (nrn_pos (he0 _ (hsub hz₁)))), min_le_left _ _, fun z hz => ?_⟩
    have h1 : (nrn (e z₁) - dot Y (e z₁)) / nrn (e z₁) ≤ (nrn (e z) - dot Y (e z)) / nrn (e z) := hmin hz
    have h2 := (min_le_right 1 _).trans h1
    have hn := nrn_pos (he0 z (hsub hz))
    rw [le_div_iff₀ hn] at h2
    rw [hre]; linarith
  set a : ℝ := 1 - κ ^ 2 / 8 with hadef
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  have ha0 : 0 < a := by rw [hadef]; linarith
  have ha1 : a < 1 := by rw [hadef]; have : 0 < κ ^ 2 := by positivity
                         linarith
  have ha : |a| < 1 := by rwa [abs_of_pos ha0]
  set c : ℝ := √(1 - a ^ 2) with hcdef
  have hc : c ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the cutoff
  let χ : ContDiffBump (0 : ℂ) := ⟨r, (r + ρ) / 2, by linarith, by linarith⟩
  set Q : ℂ → V 1 := fun z => nrP p1 p2 a c (e z) with hQ
  have hQs : ∀ z ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ Q z := fun z hz =>
    (nrP_contDiffAt hp ha (he0 z hz)).comp z hes.contDiffAt
  have hloc : ∀ z ∈ ball (0 : ℂ) r, (fun z => χ z • Q z) =ᶠ[𝓝 z] Q := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
  have hbr : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_closedBall.trans hsub
  have hfd : ∀ z ∈ ball (0 : ℂ) r, ∀ v, fderiv ℝ (fun z => χ z • Q z) z v =
      fderiv ℝ (nrP p1 p2 a c) (e z) (fderiv ℝ e z v) := by
    intro z hz v
    rw [(hloc z hz).fderiv_eq, hQ]
    have := fderiv_comp z ((nrP_contDiffAt (c := c) hp ha (he0 z (hbr hz))).differentiableAt (by simp))
      (hes.contDiffAt.differentiableAt (by simp))
    exact congrArg (fun L => L v) this
  have hval : ∀ z ∈ ball (0 : ℂ) r, χ z • Q z = Q z := fun z hz => (hloc z hz).self_of_nhds
  refine ⟨fun z => χ z • Q z, fun z => (1 - a ^ 2) / Complex.normSq (nrn (e z) + a * nrR1 p1 p2 (e z)),
    nrJ (1, 0), ⟨?_, hr, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ ball (0 : ℂ) ρ
    · exact χ.contDiffAt.smul (hQs z hz)
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro h
        have h1 : ‖z‖ ≤ (r + ρ) / 2 := by simpa using h
        have h2 : ρ ≤ ‖z‖ := by simpa using hz
        linarith
      have h3 : (fun z => χ z • Q z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        rw [hw]; exact zero_smul _ _
      exact contDiffAt_const.congr_of_eventuallyEq h3
  · intro z hz
    change dot (χ z • Q z) (χ z • Q z) = 1
    rw [hval z hz]
    exact nrP_dot hp ha hc (he0 z (hbr hz))
  · intro z hz w hw h
    simp only [hval z hz, hval w hw] at h
    obtain ⟨t, ht, h1⟩ := nrP_inj hp ha hc (he0 z (hbr hz)) (he0 w (hbr hw)) h
    have h2 := (hH.2.1 (e w) (he0 w (hbr hw))).unique ⟨ht, by rw [← h1]; exact heS (hbr hz)⟩
      ⟨one_pos, by rw [one_smul]; exact heS (hbr hw)⟩
    rw [h2, one_smul] at h1
    exact heinj (hbr hz) (hbr hw) h1
  · intro z hz
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd z hz] at hv
    obtain ⟨t, ht⟩ := nrP_imm hp ha hc (he0 z (hbr hz)) _ hv
    have h1 : (fun z => H (e z)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (hbr hz)] with w hw using heS hw
    have h2 : fderiv ℝ H (e z) (fderiv ℝ e z v) = 0 := by
      have := fderiv_comp z (hH.1.contDiffAt.differentiableAt (x := e z) (by simp))
        (hes.contDiffAt.differentiableAt (x := z) (by simp))
      have h3 := congrArg (fun L => L v) this
      have h4 : fderiv ℝ (H ∘ e) z = 0 := by
        rw [show H ∘ e = fun z => H (e z) from rfl, h1.fderiv_eq]; simp
      rw [h4] at h3
      exact h3.symm
    rw [ht, map_smul, smul_eq_mul] at h2
    have h5 := (mul_eq_zero.1 h2).resolve_right (hH.2.2 _ (heS (hbr hz))).ne'
    rw [h5, zero_smul] at ht
    exact (injective_iff_map_eq_zero _).1 (heimm z (hbr hz)) v ht
  · intro z hz
    have hz0 := he0 z (hbr hz)
    have hn : ContDiffAt ℝ ∞ (fun z => ((nrn (e z) : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z ((nrn_hasFDerivAt hz0).comp z hes.contDiffAt)
    have h1 : ContDiffAt ℝ ∞ (fun z => nrR1 p1 p2 (e z)) z :=
      (nrR1 p1 p2).contDiff.contDiffAt.comp z hes.contDiffAt
    have hD := hn.add (contDiffAt_const (c := (a : ℂ)) |>.mul h1)
    have hN : ContDiffAt ℝ ∞ (fun z => Complex.normSq (nrn (e z) + a * nrR1 p1 p2 (e z))) z := by
      have e1 := Complex.reCLM.contDiff.contDiffAt.comp z hD
      have e2 := Complex.imCLM.contDiff.contDiffAt.comp z hD
      refine ((e1.mul e1).add (e2.mul e2)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      exact Complex.normSq_apply _
    exact (contDiffAt_const.div hN fun h => nrD_ne hp ha hz0 (Complex.normSq_eq_zero.1 h)).contDiffWithinAt
  · intro z hz
    have hz0 := he0 z (hbr hz)
    refine ⟨div_pos (by nlinarith) (Complex.normSq_pos.2 (nrD_ne hp ha hz0)), ?_⟩
    have h1 : ∀ v, liouville (χ z • Q z) (fderiv ℝ (fun z => χ z • Q z) z v) =
        (1 - a ^ 2) / Complex.normSq (nrn (e z) + a * nrR1 p1 p2 (e z)) * liouville (e z) (fderiv ℝ e z v) := by
      intro v
      rw [hval z hz, hfd z hz]
      exact nrP_liou hp ha hc hz0 _
    unfold charField ds dt
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [h1]; ring
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [h1]; ring
  · rw [nr_dot, nr1_J, nr2_J]; simp
  · intro z hz
    have hz0 := he0 z (hbr hz)
    have hD := nrD_ne hp ha hz0
    change 1 / 2 < dot (nrJ (1, 0)) (χ z • Q z)
    rw [hval z hz]
    change 1 / 2 < dot (nrJ (1, 0)) (nrP p1 p2 a c (e z))
    have h1 : ∀ x : V 1, dot (nrJ (1, 0)) x = (nr1 x).re := by
      intro x
      rw [dot_four, nrJ_apply, nr1_apply]; simp
    rw [h1]
    unfold nrP
    rw [nr1_J]
    have hN := Complex.normSq_pos.2 hD
    rw [Complex.div_re, ← add_div, lt_div_iff₀ hN]
    have hsq : (nrR1 p1 p2 (e z)).re ^ 2 + (nrR1 p1 p2 (e z)).im ^ 2 ≤ nrn (e z) ^ 2 := by
      rw [← nrR_norm hp (e z), Complex.normSq_apply]
      nlinarith [Complex.normSq_nonneg (nrR2 p1 p2 (e z))]
    have h2 := nr_half κ _ _ _ (nrn_pos hz0) hκ0 hκ1 hsq (hκ z (ball_subset_closedBall hz))
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [← hadef] at h2
    linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) :
    ∃ (e' : ℂ → V 1) (g : ℂ → ℝ) (p : V 1), IsEmbeddedDisk roundH e' r ∧
      ContDiffOn ℝ ∞ g (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z) ∧
      dot p p = 1 ∧ ∀ z ∈ ball (0 : ℂ) r, 1 / 2 < dot p (e' z) :=
  ncl_RS H hH e ρ he r hr hrρ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` embed the disk of radius `ρ` into a strictly star-shaped level, and let `1 < r < ρ`. There is a disk `e'`,
embedded on the disk of radius `r` in the round sphere, whose characteristic field there is a smooth positive
multiple of that of `e`, and whose image of that disk lies in an open half-space at distance `1/2` from the origin. -/
theorem exists_disk_round_halfSpace (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) :
    ∃ (e' : ℂ → V 1) (g : ℂ → ℝ) (p : V 1), IsEmbeddedDisk roundH e' r ∧
      ContDiffOn ℝ ∞ g (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z) ∧
      dot p p = 1 ∧ ∀ z ∈ ball (0 : ℂ) r, 1 / 2 < dot p (e' z) := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
