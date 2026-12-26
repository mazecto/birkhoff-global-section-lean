import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopEigenWind_le_of_inner_le
import Theorems.Thm_FiniteEnergyPlane_asympOp_frame_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_unitaryXiFrame_hasXiLoopWind_iff
import Theorems.Thm_FiniteEnergyPlane_hasEigenWind_iff_hasLoopEigenWind
import Theorems.Thm_FiniteEnergyPlane_exists_isLoopEigen_hasLoopEigenWind_linearIndependent
import Theorems.Thm_FiniteEnergyPlane_false_of_three_hasLoopEigenWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopEigenWind_mono
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_abs_omega0_le
import Theorems.Thm_FiniteEnergyPlane_isAsymptoticEigen_apply_ne_zero
import Theorems.Thm_FiniteEnergyPlane_isInXi_linearizedReeb_deriv
import Mathlib

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology CauchyRiemannIndex
open scoped ContDiff ENNReal Real

private lemma omega0_antisymm' (u v : V 1) : omega0 u v = -omega0 v u := by
  simp [omega0, dot, j0, Fin.sum_univ_succ]
  ring

/-- Matrices acting on `ℝ²` as continuous linear maps. -/
private noncomputable abbrev cjs_mE (A : Mat 1) : Vec 1 →L[ℝ] Vec 1 :=
  Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) A

private lemma cjs_mE_JJ (v : Vec 1) : cjs_mE (J₀ 1) (cjs_mE (J₀ 1) v) = -v := by
  have : cjs_mE (J₀ 1 * J₀ 1) v = cjs_mE (J₀ 1) (cjs_mE (J₀ 1) v) := by
    simp [cjs_mE, map_mul]
  rw [← this, show J₀ 1 * J₀ 1 = -1 from Matrix.J_squared _ _]
  simp [cjs_mE, map_neg, map_one]

/-- The basis vector `eᵢ`. -/
private noncomputable abbrev cjs_eb (i : Fin 1 ⊕ Fin 1) : Vec 1 := EuclideanSpace.single i (1 : ℝ)

private lemma cjs_sum_inner_single (b : Vec 1) : ∑ i, (inner ℝ (cjs_eb i) b) • cjs_eb i = b := by
  have := (EuclideanSpace.basisFun (Fin 1 ⊕ Fin 1) ℝ).sum_repr' b
  simpa [cjs_eb] using this

/-- `j0` as a continuous linear map. -/
private noncomputable def cjs_j0L : V 1 →L[ℝ] V 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := j0
      map_add' := fun u v => by funext k; simp only [j0, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        funext k; simp only [j0, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def cjs_omegaL : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp cjs_j0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) k)

private lemma cjs_omegaL_apply (u v : V 1) : cjs_omegaL u v = omega0 u v := by
  simp [cjs_omegaL, omega0, dot, ContinuousLinearMap.sum_apply, cjs_j0L]

/-- Coordinates of `w` in the frame map `Zt`: `Σᵢ ω₀(Zt(-J₀ eᵢ), w) eᵢ`. -/
private noncomputable def cjs_pull (Zt : Vec 1 →L[ℝ] V 1) (w : V 1) : Vec 1 :=
  ∑ i, omega0 (Zt (-(cjs_mE (J₀ 1) (cjs_eb i)))) w • cjs_eb i

private lemma cjs_pull_left (Zt : Vec 1 →L[ℝ] V 1)
    (hω : ∀ a b, omega0 (Zt a) (Zt b) = inner ℝ (Matrix.toEuclideanLin (J₀ 1) a) b)
    (b : Vec 1) : cjs_pull Zt (Zt b) = b := by
  simp only [cjs_pull, hω]
  conv_rhs => rw [← cjs_sum_inner_single b]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Matrix.toEuclideanLin (J₀ 1) (-(cjs_mE (J₀ 1) (cjs_eb i))) =
    cjs_mE (J₀ 1) (-(cjs_mE (J₀ 1) (cjs_eb i))) from rfl, map_neg, cjs_mE_JJ, neg_neg]

private lemma cjs_inj (Zt : Vec 1 →L[ℝ] V 1)
    (hω : ∀ a b, omega0 (Zt a) (Zt b) = inner ℝ (Matrix.toEuclideanLin (J₀ 1) a) b)
    {a b : Vec 1} (h : Zt a = Zt b) : a = b := by
  rw [← cjs_pull_left Zt hω a, h, cjs_pull_left Zt hω b]

private lemma cjs_normJ (a : Vec 1) : ‖cjs_mE (J₀ 1) a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [cjs_mE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks]
  ring

section
variable {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {P : ReebOrbit H}
  {Z : ℝ → Vec 1 →L[ℝ] V 1}

private lemma cjs_pull_contDiff (hZ : IsUnitaryXiFrame J P Z) {v : ℝ → V 1}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun t => cjs_pull (Z t) (v t)) := by
  unfold cjs_pull
  refine ContDiff.sum (fun i _ => ?_)
  have h1 : ContDiff ℝ ∞ (fun t => omega0 (Z t (-(cjs_mE (J₀ 1) (cjs_eb i)))) (v t)) := by
    simp_rw [← cjs_omegaL_apply]
    exact (cjs_omegaL.contDiff.comp (hZ.1.clm_apply contDiff_const)).clm_apply hv
  exact h1.smul contDiff_const

private lemma cjs_pull_right (hZ : IsUnitaryXiFrame J P Z) {v : ℝ → V 1} (hv : IsXiLoop P v)
    (t : ℝ) : Z t (cjs_pull (Z t) (v t)) = v t := by
  obtain ⟨a, ha⟩ := (hZ.2.2 t).2.1 (v t) (hv.2.2 t)
  rw [← ha, cjs_pull_left _ (hZ.2.2 t).2.2.2]

private lemma cjs_pull_isLoop (hZ : IsUnitaryXiFrame J P Z) {v : ℝ → V 1} (hv : IsXiLoop P v) :
    ContDiff ℝ ∞ (fun t => cjs_pull (Z t) (v t)) ∧
      Function.Periodic (fun t => cjs_pull (Z t) (v t)) 1 := by
  refine ⟨cjs_pull_contDiff hZ hv.1, fun t => ?_⟩
  show cjs_pull (Z (t + 1)) (v (t + 1)) = cjs_pull (Z t) (v t)
  rw [hZ.2.1 t, hv.2.1 t]


end

/-- Lower bound of `ω₀(v, J v)` on `ξ`. -/
private lemma cjs_lower (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) : ∃ c > 0, ∀ x ∈ energySurface H, ∀ v, IsInXi H x v →
      c * ‖v‖ ^ 2 ≤ omega0 v (J x v) := by
  have hcd : Continuous (fderiv ℝ H) := hH.1.continuous_fderiv (by simp)
  have hω : Continuous fun q : V 1 × V 1 => omega0 q.1 q.2 := by
    simp_rw [← cjs_omegaL_apply]
    exact (cjs_omegaL.continuous.comp continuous_fst).clm_apply continuous_snd
  set K : Set (V 1 × V 1) := (energySurface H ×ˢ sphere (0 : V 1) 1) ∩ {q | IsInXi H q.1 q.2} with hK
  have hKc : IsCompact K := by
    refine ((isCompact_energySurface H hH).prod (isCompact_sphere _ _)).inter_right ?_
    have h1 : IsClosed {q : V 1 × V 1 | liouville q.1 q.2 = 0} :=
      isClosed_eq (hω.div_const 2) continuous_const
    have h2 : IsClosed {q : V 1 × V 1 | fderiv ℝ H q.1 q.2 = 0} :=
      isClosed_eq ((hcd.comp continuous_fst).clm_apply continuous_snd) continuous_const
    exact h1.inter h2
  have hfc : Continuous fun q : V 1 × V 1 => omega0 q.2 (J q.1 q.2) :=
    hω.comp (continuous_snd.prodMk ((hJ.1.continuous.comp continuous_fst).clm_apply continuous_snd))
  have hsc : ∀ (a : ℝ) (x v : V 1), omega0 (a • v) (J x (a • v)) = a ^ 2 * omega0 v (J x v) := by
    intro a x v
    simp only [← cjs_omegaL_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have hz : ∀ x, omega0 (0 : V 1) (J x 0) = 0 := fun x => by simp [← cjs_omegaL_apply]
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ q ∈ K, c ≤ omega0 q.2 (J q.1 q.2) := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by rw [h] at hq; exact hq.elim⟩
    · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn h hfc.continuousOn
      refine ⟨_, (hJ.2 q.1 hq.1.1 q.2 q.2 hq.2 hq.2).2.2.1 ?_, fun q' hq' => hmin hq'⟩
      intro h0
      have := hq.1.2
      rw [h0] at this; simp at this
  refine ⟨c, hc, fun x hx v hv => ?_⟩
  by_cases h0 : v = 0
  · rw [h0, hz]; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h1 := hcK (x, ‖v‖⁻¹ • v) ⟨⟨hx, by simp [norm_smul, hn.ne']⟩, by
    constructor
    · have := hv.1
      show omega0 x (‖v‖⁻¹ • v) / 2 = 0
      have h2 : omega0 x v / 2 = 0 := this
      rw [← cjs_omegaL_apply] at h2 ⊢
      rw [map_smul, smul_eq_mul, mul_div_assoc, h2, mul_zero]
    · show fderiv ℝ H x (‖v‖⁻¹ • v) = 0
      rw [map_smul, hv.2, smul_zero]⟩
  simp only [hsc] at h1
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  exact h1

/-- The winding bound persists slightly above `δ`. -/
private lemma cjs_gap (Sinf : ℝ → Mat 1) (hSinf : IsSymLoop Sinf) (hSinf' : ∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j))
    (δ : ℝ) (m : ℤ) (hm : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → μ ≤ δ → k ≤ m) :
    ∃ μ₀ > δ, ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → μ < μ₀ → k ≤ m := by
  obtain ⟨μ₁, -, -, -, -, -, h₁, -⟩ :=
    exists_isLoopEigen_hasLoopEigenWind_linearIndependent Sinf hSinf hSinf' (m + 1)
  obtain ⟨μ₀, h₀, hmin⟩ : ∃ μ₀, HasLoopEigenWind Sinf μ₀ (m + 1) ∧
      ∀ μ, HasLoopEigenWind Sinf μ (m + 1) → μ₀ ≤ μ := by
    by_cases h : ∃ μ, HasLoopEigenWind Sinf μ (m + 1) ∧ μ < μ₁
    · obtain ⟨μ, hμ, hlt⟩ := h
      refine ⟨μ, hμ, fun μ' hμ' => not_lt.1 fun hlt' => ?_⟩
      exact false_of_three_hasLoopEigenWind Sinf hSinf hSinf' hlt' hlt hμ' hμ h₁
    · push_neg at h
      exact ⟨μ₁, h₁, h⟩
  refine ⟨μ₀, not_le.1 fun h => by have := hm _ _ h₀ h; omega, fun μ k hk hlt => ?_⟩
  have h1 := hasLoopEigenWind_mono Sinf hSinf hSinf' hk h₀ hlt
  rcases h1.lt_or_eq with h2 | h2
  · omega
  · subst h2; exact absurd (hmin μ hk) (not_le.2 hlt)

private theorem cjs_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ n, IsCompatibleXiStructure H (Js n))
    (hconv : TendstoUniformlyOn Js J atTop (energySurface H)) (P : ReebOrbit H) (δ : ℝ) (hδ : δ < 0) (m : ℤ)
    (hm : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → μ ≤ δ → k ≤ m) :
    ∀ᶠ n in atTop, ∀ (μ : ℝ) (k : ℤ), HasEigenWind (Js n) P μ k → μ ≤ δ → k ≤ m := by
  obtain ⟨Z, hZ, hwind⟩ := exists_unitaryXiFrame_hasXiLoopWind_iff H hH J hJ P
  obtain ⟨Sinf, hSinf, hSinf', hA, -⟩ := (asympOp_frame_bridge H hH J hJ P).2 Z hZ
  have hiff := hasEigenWind_iff_hasLoopEigenWind J P Z hZ hwind Sinf hSinf hSinf' hA
  obtain ⟨μ₀, hμ₀, hgap⟩ := cjs_gap Sinf hSinf hSinf' δ m fun μ k h => hm μ k ((hiff μ k).2 h)
  obtain ⟨ν, hν1, hν2⟩ := exists_between (lt_min hμ₀ hδ)
  have hν0 : ν < 0 := hν2.trans_le (min_le_right _ _)
  have hνμ : ν < μ₀ := hν2.trans_le (min_le_left _ _)
  obtain ⟨c, hc, hlow⟩ := cjs_lower H hH J hJ
  have hδ0 : δ ≠ 0 := hδ.ne
  have hη : 0 < 1 - ν / δ := by rw [sub_pos, div_lt_one_of_neg hδ]; exact hν1
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv (c * (1 - ν / δ) / 4) (by positivity)] with n hn μ k hμk hμδ
  have hcomp : ∀ x ∈ energySurface H, ∀ v, IsInXi H x v → ν / δ * omega0 v (J x v) ≤ omega0 v (Js n x v) := by
    intro x hx v hv
    have h1 : omega0 v (J x v) - omega0 v (Js n x v) = omega0 v ((J x - Js n x) v) := by
      simp only [← cjs_omegaL_apply, ContinuousLinearMap.sub_apply, map_sub]
    have h2 := (le_abs_self _).trans (abs_omega0_le v ((J x - Js n x) v))
    have h3 : ‖(J x - Js n x) v‖ ≤ c * (1 - ν / δ) / 4 * ‖v‖ := by
      refine ((J x - Js n x).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← dist_eq_norm]; exact (hn x hx).le
    have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg v)
    have h5 := mul_le_mul_of_nonneg_left (hlow x hx v hv) hη.le
    rw [← h1] at h2
    push_cast at h2
    generalize ν / δ = q at *
    generalize omega0 v (J x v) = A at *
    generalize omega0 v (Js n x v) = B at *
    generalize ‖(J x - Js n x) v‖ = N at *
    nlinarith
  obtain ⟨⟨v, hv⟩, hall⟩ := hμk
  have hvw := hall v hv
  obtain ⟨hvl, -, heq⟩ := id hv
  set ζ : ℝ → Vec 1 := fun t => cjs_pull (Z t) (v t) with hζ
  obtain ⟨hs, hp⟩ := cjs_pull_isLoop hZ hvl
  have hfun : (fun t => Z t (ζ t)) = v := funext fun t => cjs_pull_right hZ hvl t
  have hfunt : ∀ t, Z t (ζ t) = v t := fun t => cjs_pull_right hZ hvl t
  have hζ0 : ∀ t, ζ t ≠ 0 := by
    intro t h
    have h1 := hfunt t
    rw [h, map_zero] at h1
    exact isAsymptoticEigen_apply_ne_zero H hH (Js n) (hJs n) P μ v hv t h1.symm
  have hζw : HasLoopWind (fun t => vecToC (ζ t)) k := by
    refine (hwind ζ hs.continuous hp hζ0 k).1 ?_
    rw [hfun]; exact hvw
  obtain ⟨μ', hμ', he⟩ := exists_hasLoopEigenWind_le_of_inner_le Sinf hSinf hSinf' ν k ζ (deriv ζ)
    (fun t => (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt) hζw (fun t => by
      set x := P.x (P.T * t) with hx
      have hxS : x ∈ energySurface H := P.mem _
      set a : Vec 1 := -(Matrix.toEuclideanLin (J₀ 1) (deriv ζ t)) - Matrix.toEuclideanLin (Sinf t) (ζ t) with ha
      set X : V 1 := -(deriv v t) + P.T • fderiv ℝ (reeb H) x (v t) with hX
      have hXξ : IsInXi H x X :=
        isInXi_linearizedReeb_deriv H hH P v (hvl.1.differentiable (by simp)) hvl.2.2 t
      have hvξ : IsInXi H x (v t) := hvl.2.2 t
      have h1 : J x X = Z t a := by
        have h2 := hA ζ hs hp t
        rw [hfun] at h2
        exact h2
      have h2 : Js n x X = μ • v t := heq t
      have h3 : Z t (-(cjs_mE (J₀ 1) a)) = X := by
        rw [map_neg]
        have h4 := (hZ.2.2 t).2.2.1 a
        rw [show cjs_mE (J₀ 1) a = Matrix.toEuclideanLin (J₀ 1) a from rfl, ← h4, ← h1,
          (hJ.2 x hxS X X hXξ hXξ).2.1, neg_neg]
      have h5 : X = -(μ • Js n x (v t)) := by
        have h6 := (hJs n).2 x hxS X X hXξ hXξ
        rw [← map_smul, ← h2, h6.2.1, neg_neg]
      have hω := (hZ.2.2 t).2.2.2
      have h7 : inner ℝ a (ζ t) = μ * omega0 (v t) (Js n x (v t)) := by
        have h8 := hω (-(cjs_mE (J₀ 1) a)) (ζ t)
        have hJ2 : Matrix.toEuclideanLin (J₀ 1) (-(cjs_mE (J₀ 1) a)) = a := by
          show cjs_mE (J₀ 1) (-(cjs_mE (J₀ 1) a)) = a
          rw [map_neg, cjs_mE_JJ, neg_neg]
        rw [hJ2, h3, hfunt, h5] at h8
        rw [← h8]
        have h9 : omega0 (Js n x (v t)) (v t) = -omega0 (v t) (Js n x (v t)) := omega0_antisymm' _ _
        rw [← cjs_omegaL_apply, map_neg, map_smul]
        simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, cjs_omegaL_apply, smul_eq_mul, h9]
        ring
      have h10 : ‖ζ t‖ ^ 2 = omega0 (v t) (J x (v t)) := by
        have h8 := hω (ζ t) (cjs_mE (J₀ 1) (ζ t))
        have h11 := (hZ.2.2 t).2.2.1 (ζ t)
        rw [show Matrix.toEuclideanLin (J₀ 1) (ζ t) = cjs_mE (J₀ 1) (ζ t) from rfl] at h8 h11
        rw [← h11, hfunt] at h8
        rw [h8, real_inner_self_eq_norm_sq, cjs_normJ]
      rw [h7, h10]
      have hpos : 0 ≤ omega0 (v t) (J x (v t)) := (mul_nonneg hc.le (sq_nonneg _)).trans (hlow x hxS _ hvξ)
      have h12 := hcomp x hxS _ hvξ
      have h13 : 0 ≤ omega0 (v t) (Js n x (v t)) :=
        (mul_nonneg (div_nonneg_of_nonpos hν0.le hδ.le) hpos).trans h12
      calc μ * omega0 (v t) (Js n x (v t)) ≤ δ * omega0 (v t) (Js n x (v t)) := mul_le_mul_of_nonneg_right hμδ h13
        _ ≤ δ * (ν / δ * omega0 (v t) (J x (v t))) := mul_le_mul_of_nonpos_left h12 hδ.le
        _ = ν * omega0 (v t) (J x (v t)) := by field_simp)
  exact hgap μ' k he (hμ'.trans_lt hνμ)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ n, IsCompatibleXiStructure H (Js n))
    (hconv : TendstoUniformlyOn Js J atTop (energySurface H)) (P : ReebOrbit H) (δ : ℝ) (hδ : δ < 0) (m : ℤ)
    (hm : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → μ ≤ δ → k ≤ m) :
    ∀ᶠ n in atTop, ∀ (μ : ℝ) (k : ℤ), HasEigenWind (Js n) P μ k → μ ≤ δ → k ≤ m :=
  cjs_main H hH J hJ Js hJs hconv P δ hδ m hm

end

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Upper bounds on eigen-windings are stable under small changes of the complex structure. Let `J` and `Js n` be
compatible structures with `Js n → J` uniformly on the level, let `P` be a periodic Reeb orbit and `δ < 0`. If every
eigenvalue `μ ≤ δ` of the asymptotic operator of `(P, J)` has winding number at most `m`, then for all large `n` every
eigenvalue `μ ≤ δ` of the asymptotic operator of `(P, Js n)` has winding number at most `m`. -/
theorem eventually_forall_hasEigenWind_le_of_tendstoUniformlyOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ n, IsCompatibleXiStructure H (Js n))
    (hconv : TendstoUniformlyOn Js J atTop (energySurface H)) (P : ReebOrbit H) (δ : ℝ) (hδ : δ < 0) (m : ℤ)
    (hm : ∀ (μ : ℝ) (k : ℤ), HasEigenWind J P μ k → μ ≤ δ → k ≤ m) :
    ∀ᶠ n in atTop, ∀ (μ : ℝ) (k : ℤ), HasEigenWind (Js n) P μ k → μ ≤ δ → k ≤ m := by
  first
  | exact _root_.solution H hH J hJ Js hJs hconv P δ hδ m hm
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
