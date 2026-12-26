import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Mathlib.Tactic

section


open scoped ContDiff

namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOL_field
section
open Set
open TangentialHessian

/-- position as a complex number -/
private def zc (s : Phase) : ℂ := ⟨s 0, s 1⟩

end

-- part KOC_wg
section
open Set Filter Topology Real
open scoped ContDiff

private theorem contDiff_zc : ContDiff ℝ ∞ zc := by
  have : zc = fun s : Phase => ((s 0 : ℝ) : ℂ) + ((s 1 : ℝ) : ℂ) * Complex.I := by funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

private theorem zc_smul (r : ℝ) (s : Phase) : zc (r • s) = r * zc s := by apply Complex.ext <;> simp [zc]

private theorem zc_zero : zc 0 = 0 := by apply Complex.ext <;> simp [zc]
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}
end

end

-- part KOI_table
section

private def pu : ℚ := 314160 / 100000
namespace Row
end Row

end

-- part KOD_page
section
open Set Filter Topology Real
open scoped ContDiff

/-- A smooth coordinate `W` that completes the position to a homogeneous coordinate system, and smooth rays onto `K`. -/
private structure PageData (K : Set Phase) (W : Phase → ℂ) (S : ℂ × ℂ → Phase) (l : Phase → ℝ) : Prop where
  Ws : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s
  Ss : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q
  zS : ∀ q, zc (S q) = q.1
  WS : ∀ q, W (S q) = q.2
  SW : ∀ s, S (zc s, W s) = s
  hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s
  odd : ∀ s, W (-s) = -W s
  l0 : ∀ y, y ≠ 0 → 0 < l y
  lK : ∀ y, y ≠ 0 → l y • y ∈ K
  ls : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ l y
  uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t
  zero : (0 : Phase) ∉ K

/-- a plane vector as a complex number -/
private def cu (u : Plane) : ℂ := ⟨u 0, u 1⟩

private theorem cu_inj {u v : Plane} (h : cu u = cu v) : u = v := by
  funext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private theorem contDiff_cu : ContDiff ℝ ∞ cu := by
  have : cu = fun u : Plane => ((u 0 : ℝ) : ℂ) + ((u 1 : ℝ) : ℂ) * Complex.I := by funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)

private theorem contDiff_planeNormSq : ContDiff ℝ ∞ planeNormSq := ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)

/-- the disk as a graph over half-lines -/
private def Xq (u : Plane) : ℂ × ℂ := (2 * cu u, ((1 - planeNormSq u : ℝ) : ℂ))

private theorem contDiff_Xq : ContDiff ℝ ∞ Xq :=
  (contDiff_const.mul contDiff_cu).prodMk (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_planeNormSq))

private theorem Xq_ne (u : Plane) : Xq u ≠ 0 := fun h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Xq, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero] at h1 h2
  have a0 : u 0 = 0 := congrArg Complex.re h1
  have a1 : u 1 = 0 := congrArg Complex.im h1
  rw [planeNormSq, a0, a1] at h2; norm_num at h2
section
variable {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}

/-- the page -/
private def pg (S : ℂ × ℂ → Phase) (l : Phase → ℝ) (u : Plane) : Phase := l (S (Xq u)) • S (Xq u)

private theorem PageData.W0 (D : PageData K W S l) : W 0 = 0 := by
  have := D.odd 0; rw [neg_zero] at this; exact self_eq_neg.1 this

private theorem PageData.ext (D : PageData K W S l) {s u : Phase} (h1 : zc s = zc u) (h2 : W s = W u) : s = u := by
  rw [← D.SW s, ← D.SW u, h1, h2]

private theorem PageData.S_ne (D : PageData K W S l) (u : Plane) : S (Xq u) ≠ 0 := fun h => Xq_ne u (by
  refine Prod.ext ?_ ?_
  · rw [← D.zS, h, zc_zero]; rfl
  · rw [← D.WS, h, D.W0]; rfl)

/-- the scale along the page -/
private def lam (S : ℂ × ℂ → Phase) (l : Phase → ℝ) (u : Plane) : ℝ := l (S (Xq u))

private theorem PageData.lam_pos (D : PageData K W S l) (u : Plane) : 0 < lam S l u := D.l0 _ (D.S_ne u)

private theorem PageData.lam_smooth (D : PageData K W S l) (u : Plane) : ContDiffAt ℝ ∞ (lam S l) u :=
  (D.ls _ (D.S_ne u)).comp u ((D.Ss _ (Xq_ne u)).comp u contDiff_Xq.contDiffAt)

private theorem PageData.zc_pg (D : PageData K W S l) (u : Plane) : zc (pg S l u) = lam S l u * (2 * cu u) := by
  unfold pg; rw [zc_smul, D.zS]; rfl

private theorem PageData.W_pg (D : PageData K W S l) (u : Plane) : W (pg S l u) = ((lam S l u * (1 - planeNormSq u) : ℝ) : ℂ) := by
  unfold pg; rw [D.hom _ (D.l0 _ (D.S_ne u)), D.WS]
  show ((lam S l u : ℝ) : ℂ) * ((1 - planeNormSq u : ℝ) : ℂ) = _
  push_cast; ring

private theorem PageData.pg_mem (D : PageData K W S l) (u : Plane) : pg S l u ∈ K := D.lK _ (D.S_ne u)

private theorem PageData.pg_ne (D : PageData K W S l) (u : Plane) : pg S l u ≠ 0 := fun h => D.zero (h ▸ D.pg_mem u)

private theorem PageData.pg_smooth (D : PageData K W S l) (u : Plane) : ContDiffAt ℝ ∞ (pg S l) u :=
  (D.lam_smooth u).smul ((D.Ss _ (Xq_ne u)).comp u contDiff_Xq.contDiffAt)

private theorem planeNormSq_eq (u : Plane) : planeNormSq u = Complex.normSq (cu u) := by simp only [planeNormSq, cu, Complex.normSq_mk]; ring

private theorem planeNormSq_nonneg (u : Plane) : 0 ≤ planeNormSq u := by rw [planeNormSq_eq]; exact Complex.normSq_nonneg _

/-- the scale and the parameter are determined by the two coordinates -/
private theorem scale_eq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {u v : Plane} (h1 : (r : ℂ) * (2 * cu u) = t * (2 * cu v))
    (h2 : r * (1 - planeNormSq u) = t * (1 - planeNormSq v)) : r = t := by
  have e : r ^ 2 * planeNormSq u = t ^ 2 * planeNormSq v := by
    have := congrArg Complex.normSq h1
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofNat] at this
    rw [planeNormSq_eq, planeNormSq_eq]; linarith
  have hu := planeNormSq_nonneg u
  have hv := planeNormSq_nonneg v
  -- `r - t = r|u|² - t|v|²`, multiply by `r t`
  have h3 : (r - t) * (r * t + t ^ 2 * planeNormSq v) = 0 := by
    have h4 : (r - t) * (r * t) = t * (r ^ 2 * planeNormSq u) - r * (t ^ 2 * planeNormSq v) := by linear_combination (r * t) * h2
    rw [e] at h4; linear_combination h4
  have h5 : 0 < r * t + t ^ 2 * planeNormSq v := by positivity
  have := (mul_eq_zero.1 h3).resolve_right h5.ne'
  linarith

private theorem PageData.pg_inj (D : PageData K W S l) {u v : Plane} (h : pg S l u = pg S l v) : u = v := by
  have h1 : (lam S l u : ℂ) * (2 * cu u) = lam S l v * (2 * cu v) := by rw [← D.zc_pg, ← D.zc_pg, h]
  have h2 : lam S l u * (1 - planeNormSq u) = lam S l v * (1 - planeNormSq v) := by
    have : ((lam S l u * (1 - planeNormSq u) : ℝ) : ℂ) = ((lam S l v * (1 - planeNormSq v) : ℝ) : ℂ) := by rw [← D.W_pg u, ← D.W_pg v, h]
    exact_mod_cast this
  have h3 := scale_eq (D.lam_pos u) (D.lam_pos v) h1 h2
  rw [h3] at h1
  have h4 : (lam S l v : ℂ) ≠ 0 := by exact_mod_cast (D.lam_pos v).ne'
  exact cu_inj (mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ h4 h1))

private theorem zc_neg (s : Phase) : zc (-s) = -zc s := by apply Complex.ext <;> simp [zc]

/-- a point of `K` on the ray of a point of the disk is on the page -/
private theorem PageData.pg_of (D : PageData K W S l) {s : Phase} (hs : s ∈ K) {k : ℝ} (hk : 0 < k) {u : Plane} (h1 : zc s = k * (2 * cu u))
    (h2 : W s = ((k * (1 - planeNormSq u) : ℝ) : ℂ)) : s = pg S l u := by
  have e : s = k • S (Xq u) := by
    refine D.ext ?_ ?_
    · rw [zc_smul, D.zS, h1]; rfl
    · rw [D.hom _ hk, D.WS, h2]; unfold Xq; push_cast; ring
  rw [e] at hs ⊢
  unfold pg
  rw [D.uniq _ _ _ (D.S_ne u) hk (D.l0 _ (D.S_ne u)) hs (D.lK _ (D.S_ne u))]

private theorem PageData.antipodal (D : PageData K W S l) (hsym : ∀ s ∈ K, -s ∈ K) {u v : Plane} (hu : u ∈ closedUnitDisk) (hv : v ∈ closedUnitDisk) :
    pg S l u = -pg S l v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u := by
  have cn : cu (-u) = -cu u := by apply Complex.ext <;> simp [cu]
  have pn : planeNormSq (-u) = planeNormSq u := by simp [planeNormSq]
  constructor
  · intro h
    have h2 : lam S l u * (1 - planeNormSq u) = -(lam S l v * (1 - planeNormSq v)) := by
      have : ((lam S l u * (1 - planeNormSq u) : ℝ) : ℂ) = ((-(lam S l v * (1 - planeNormSq v)) : ℝ) : ℂ) := by
        rw [← D.W_pg u, h, D.odd, D.W_pg v, ← Complex.ofReal_neg]
      exact_mod_cast this
    have pu : 0 ≤ 1 - planeNormSq u := sub_nonneg.2 hu
    have pv : 0 ≤ 1 - planeNormSq v := sub_nonneg.2 hv
    have a1 := mul_nonneg (D.lam_pos u).le pu
    have a2 := mul_nonneg (D.lam_pos v).le pv
    have b1 : planeNormSq u = 1 := by
      have := (mul_eq_zero.1 (by linarith : lam S l u * (1 - planeNormSq u) = 0)).resolve_left (D.lam_pos u).ne'; linarith
    have b2 : planeNormSq v = 1 := by
      have := (mul_eq_zero.1 (by linarith : lam S l v * (1 - planeNormSq v) = 0)).resolve_left (D.lam_pos v).ne'; linarith
    refine ⟨b1, b2, ?_⟩
    have h1 : pg S l v = pg S l (-u) := by
      refine D.pg_of (D.pg_mem v) (D.lam_pos u) ?_ ?_
      · have : zc (pg S l v) = -zc (pg S l u) := by rw [h, zc_neg, neg_neg]
        rw [this, D.zc_pg, cn]; ring
      · rw [pn, D.W_pg, b1, b2]; simp
    exact D.pg_inj h1
  · rintro ⟨h1, -, rfl⟩
    have h1' : planeNormSq u = 1 := h1
    have : -pg S l (-u) = pg S l u := by
      refine D.pg_of (hsym _ (D.pg_mem _)) (D.lam_pos (-u)) ?_ ?_
      · rw [zc_neg, D.zc_pg, cn]; ring
      · rw [D.odd, D.W_pg, pn, h1']; simp
    exact this.symm

/-- the derivative of the page in the two coordinates -/
private theorem PageData.pg_deriv (D : PageData K W S l) (u ξ : Plane) : ∃ m : ℝ,
    fderiv ℝ zc (pg S l u) (fderiv ℝ (pg S l) u ξ) = 2 * (m * cu u + lam S l u * cu ξ) ∧
    fderiv ℝ W (pg S l u) (fderiv ℝ (pg S l) u ξ) = ((m * (1 - planeNormSq u) - lam S l u * (2 * (u 0 * ξ 0 + u 1 * ξ 1)) : ℝ) : ℂ) := by
  have hγ : HasDerivAt (fun t : ℝ => u + t • ξ) ξ 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add u
  have g0 : u + (0 : ℝ) • ξ = u := by simp
  have hl : HasDerivAt (fun t : ℝ => lam S l (u + t • ξ)) (fderiv ℝ (lam S l) u ξ) 0 := by
    have h : HasFDerivAt (lam S l) (fderiv ℝ (lam S l) u) (u + (0:ℝ) • ξ) := by rw [g0]; exact ((D.lam_smooth u).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt (0:ℝ) hγ
  have hp : HasDerivAt (fun t : ℝ => pg S l (u + t • ξ)) (fderiv ℝ (pg S l) u ξ) 0 := by
    have h : HasFDerivAt (pg S l) (fderiv ℝ (pg S l) u) (u + (0:ℝ) • ξ) := by rw [g0]; exact ((D.pg_smooth u).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt (0:ℝ) hγ
  have c0 : HasDerivAt (fun t : ℝ => (u + t • ξ) 0) (ξ 0) 0 := (hasDerivAt_pi.1 hγ) 0
  have c1 : HasDerivAt (fun t : ℝ => (u + t • ξ) 1) (ξ 1) 0 := (hasDerivAt_pi.1 hγ) 1
  have hcu : HasDerivAt (fun t : ℝ => cu (u + t • ξ)) (cu ξ) 0 := by
    have e : (fun t : ℝ => cu (u + t • ξ)) = fun t : ℝ => cu u + (t : ℂ) * cu ξ := by
      funext t; apply Complex.ext <;> simp [cu]
    rw [e]; simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (cu ξ)).const_add (cu u)
  refine ⟨fderiv ℝ (lam S l) u ξ, ?_, ?_⟩
  · have h1 : HasFDerivAt zc (fderiv ℝ zc (pg S l u)) (pg S l (u + (0:ℝ) • ξ)) := by
      rw [g0]; exact (contDiff_zc.differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0:ℝ) hp
    have h3 := hl.ofReal_comp.mul (hcu.const_mul (2:ℂ))
    have e : (zc ∘ fun t : ℝ => pg S l (u + t • ξ)) = fun t : ℝ => ((lam S l (u + t • ξ) : ℝ) : ℂ) * (2 * cu (u + t • ξ)) := funext fun t => D.zc_pg _
    rw [e] at h2
    rw [h2.unique h3, g0]; ring
  · have h1 : HasFDerivAt W (fderiv ℝ W (pg S l u)) (pg S l (u + (0:ℝ) • ξ)) := by
      rw [g0]; exact ((D.Ws _ (D.pg_ne u)).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt (0:ℝ) hp
    have h3 := (hl.mul (((c0.pow 2).add (c1.pow 2)).const_sub 1)).ofReal_comp
    have e : (W ∘ fun t : ℝ => pg S l (u + t • ξ)) = fun t : ℝ => ((lam S l (u + t • ξ) * (1 - ((u + t • ξ) 0 ^ 2 + (u + t • ξ) 1 ^ 2)) : ℝ) : ℂ) :=
      funext fun t => D.W_pg _
    rw [e] at h2
    rw [h2.unique h3]
    congr 1
    simp [planeNormSq]; ring

private theorem PageData.immersion (D : PageData K W S l) (u : Plane) : Function.Injective (fderiv ℝ (pg S l) u) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => ?_
  obtain ⟨m, h1, h2⟩ := D.pg_deriv u ξ
  rw [h, map_zero] at h1 h2
  have h3 : (m : ℂ) * cu u + lam S l u * cu ξ = 0 := (mul_eq_zero.1 h1.symm).resolve_left two_ne_zero
  have r0 : m * u 0 + lam S l u * ξ 0 = 0 := by have := congrArg Complex.re h3; simpa [cu] using this
  have r1 : m * u 1 + lam S l u * ξ 1 = 0 := by have := congrArg Complex.im h3; simpa [cu] using this
  have h4 : m * (1 - planeNormSq u) - lam S l u * (2 * (u 0 * ξ 0 + u 1 * ξ 1)) = 0 := by exact_mod_cast h2.symm
  have h5 : m * (1 + planeNormSq u) = 0 := by
    unfold planeNormSq at h4 ⊢; linear_combination h4 + 2 * u 0 * r0 + 2 * u 1 * r1
  have hm : m = 0 := (mul_eq_zero.1 h5).resolve_right (by have := planeNormSq_nonneg u; positivity)
  rw [hm, zero_mul, zero_add] at r0 r1
  have hl := (D.lam_pos u).ne'
  funext i; fin_cases i
  · exact (mul_eq_zero.1 r0).resolve_left hl
  · exact (mul_eq_zero.1 r1).resolve_left hl

/-- a direction that turns `W` is transverse to the page -/
private theorem PageData.transverse (D : PageData K W S l) {u : Plane} {V : Phase}
    (h : (starRingEnd ℂ (W (pg S l u)) * fderiv ℝ W (pg S l u) V).im < 0) : V ∉ range (fderiv ℝ (pg S l) u) := by
  rintro ⟨ξ, rfl⟩
  obtain ⟨m, -, h2⟩ := D.pg_deriv u ξ
  rw [h2, D.W_pg, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im] at h
  exact lt_irrefl _ h

private theorem PageData.boundary (D : PageData K W S l) : pg S l '' unitCircle = {s ∈ K | W s = 0} := by
  ext s; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : planeNormSq u = 1 := hu
    exact ⟨D.pg_mem u, by rw [D.W_pg, hu']; simp⟩
  · rintro ⟨hs, h⟩
    have hz : zc s ≠ 0 := fun hz => D.zero ((D.ext (by rw [hz, zc_zero]) (by rw [h, D.W0]) : s = 0) ▸ hs)
    have hn := norm_pos_iff.2 hz
    have hc : cu ![(zc s).re / ‖zc s‖, (zc s).im / ‖zc s‖] = ((‖zc s‖⁻¹ : ℝ) : ℂ) * zc s := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]; exact div_eq_inv_mul _ _
      · rw [Complex.im_ofReal_mul]; exact div_eq_inv_mul _ _
    have hp : planeNormSq ![(zc s).re / ‖zc s‖, (zc s).im / ‖zc s‖] = 1 := by
      rw [planeNormSq_eq, hc, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]; field_simp
    refine ⟨![(zc s).re / ‖zc s‖, (zc s).im / ‖zc s‖], hp, (D.pg_of hs (half_pos hn) ?_ ?_).symm⟩
    · rw [hc]
      have : ((‖zc s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp
    · rw [hp, h]; simp

private theorem PageData.interior (D : PageData K W S l) {s : Phase} (hs : s ∈ K) {r : ℝ} (hr : 0 < r) (h : W s = r) : ∃ u ∈ openUnitDisk, s = pg S l u := by
  set n := Complex.normSq (zc s) with hn
  have hn0 : 0 ≤ n := Complex.normSq_nonneg _
  have hq := Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + n)
  set k := (r + √(r ^ 2 + n)) / 2 with hk
  have hk0 : 0 < k := by have := Real.sqrt_nonneg (r ^ 2 + n); positivity
  have hkk : 4 * k ^ 2 - 4 * k * r - n = 0 := by rw [hk]; linear_combination hq
  have hc : cu ![(zc s).re / (2 * k), (zc s).im / (2 * k)] = (((2 * k)⁻¹ : ℝ) : ℂ) * zc s := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]; exact div_eq_inv_mul _ _
    · rw [Complex.im_ofReal_mul]; exact div_eq_inv_mul _ _
  have hp : k * (1 - planeNormSq ![(zc s).re / (2 * k), (zc s).im / (2 * k)]) = r := by
    rw [planeNormSq_eq, hc, Complex.normSq_mul, Complex.normSq_ofReal, ← hn]
    field_simp; linear_combination hkk
  refine ⟨![(zc s).re / (2 * k), (zc s).im / (2 * k)], ?_, D.pg_of hs hk0 ?_ ?_⟩
  · show planeNormSq _ < 1
    by_contra hge
    have := mul_nonneg hk0.le (sub_nonneg.2 (not_lt.1 hge)); linarith
  · rw [hc]
    have : ((k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    push_cast; field_simp
  · rw [hp, h]
end

end

-- part PUB_page
section
open Set
open scoped ContDiff

private theorem pub_page {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hS : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q)
    (hSW : ∀ q, zc (S q) = q.1 ∧ W (S q) = q.2) (hWS : ∀ s, S (zc s, W s) = s)
    (hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) (odd : ∀ s, W (-s) = -W s)
    (hl : ∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y)
    (uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t)
    (h0 : (0 : Phase) ∉ K) (hsym : ∀ s ∈ K, -s ∈ K) :
    ∃ page : Plane → Phase, (∀ u, page u ∈ K) ∧ (∀ u, ContDiffAt ℝ ∞ page u) ∧ Function.Injective page ∧
      (∀ u, Function.Injective (fderiv ℝ page u)) ∧ page '' unitCircle = {s ∈ K | W s = 0} ∧
      (∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk, (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)) ∧
      (∀ u ∈ openUnitDisk, ∃ r : ℝ, 0 < r ∧ W (page u) = r) ∧
      (∀ s ∈ K, ∀ r : ℝ, 0 < r → W s = r → ∃ u ∈ openUnitDisk, s = page u) ∧
      ∀ (u : Plane) (V : Phase), (starRingEnd ℂ (W (page u)) * fderiv ℝ W (page u) V).im < 0 → V ∉ Set.range (fderiv ℝ page u) := by
  have D : PageData K W S l := ⟨hW, hS, fun q => (hSW q).1, fun q => (hSW q).2, hWS, hom, odd, fun y hy => (hl y hy).1,
    fun y hy => (hl y hy).2.1, fun y hy => (hl y hy).2.2, uniq, h0⟩
  refine ⟨pg S l, D.pg_mem, D.pg_smooth, fun u v h => D.pg_inj h, D.immersion, D.boundary, fun u hu v hv => D.antipodal hsym hu hv,
    fun u hu => ⟨_, mul_pos (D.lam_pos u) (sub_pos.2 hu), D.W_pg u⟩, fun s hs r hr h => D.interior hs hr h, fun u V h => D.transverse h⟩

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hS : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q)
    (hSW : ∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) (hWS : ∀ s, S (⟨s 0, s 1⟩, W s) = s)
    (hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) (odd : ∀ s, W (-s) = -W s)
    (hl : ∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y)
    (uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t)
    (h0 : (0 : Phase) ∉ K) (hsym : ∀ s ∈ K, -s ∈ K) :
    ∃ page : Plane → Phase, (∀ u, page u ∈ K) ∧ (∀ u, ContDiffAt ℝ ∞ page u) ∧ Function.Injective page ∧
      (∀ u, Function.Injective (fderiv ℝ page u)) ∧ page '' unitCircle = {s ∈ K | W s = 0} ∧
      (∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk, (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)) ∧
      (∀ u ∈ openUnitDisk, ∃ r : ℝ, 0 < r ∧ W (page u) = r) ∧
      (∀ s ∈ K, ∀ r : ℝ, 0 < r → W s = r → ∃ u ∈ openUnitDisk, s = page u) ∧
      ∀ (u : Plane) (V : Phase), (starRingEnd ℂ (W (page u)) * fderiv ℝ W (page u) V).im < 0 → V ∉ Set.range (fderiv ℝ page u) :=
  BirkhoffGlobalSection.LaunchBound.pub_page hW hS hSW hWS hom odd hl uniq h0 hsym

end

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Let `K ⊂ ℝ⁴` be symmetric and star-shaped with smooth radial function `l`, and let `W` be an odd homogeneous complex function which together
with `z = s₀ + i s₁` is a smooth coordinate system away from the origin. Then `{W ≥ 0} ∩ K` is a smoothly embedded closed disk with boundary
`{W = 0} ∩ K`. It meets its antipodal image only along the boundary, and tangent vectors do not turn `W`. -/
theorem exists_embedded_page_of_homogeneous_coordinate {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hS : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q)
    (hSW : ∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) (hWS : ∀ s, S (⟨s 0, s 1⟩, W s) = s)
    (hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) (odd : ∀ s, W (-s) = -W s)
    (hl : ∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y)
    (uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t)
    (h0 : (0 : Phase) ∉ K) (hsym : ∀ s ∈ K, -s ∈ K) :
    ∃ page : Plane → Phase, (∀ u, page u ∈ K) ∧ (∀ u, ContDiffAt ℝ ∞ page u) ∧ Function.Injective page ∧
      (∀ u, Function.Injective (fderiv ℝ page u)) ∧ page '' unitCircle = {s ∈ K | W s = 0} ∧
      (∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk, (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)) ∧
      (∀ u ∈ openUnitDisk, ∃ r : ℝ, 0 < r ∧ W (page u) = r) ∧
      (∀ s ∈ K, ∀ r : ℝ, 0 < r → W s = r → ∃ u ∈ openUnitDisk, s = page u) ∧
      ∀ (u : Plane) (V : Phase), (starRingEnd ℂ (W (page u)) * fderiv ℝ W (page u) V).im < 0 → V ∉ Set.range (fderiv ℝ page u) := by
  first
  | exact _root_.solution hW hS hSW hWS hom odd hl uniq h0 hsym
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
