import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_scaleToS_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_proj_aCoord_of_level_tendsto
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_prodMk
import Theorems.Thm_IteratedFDeriv_tendstoUniformlyOn_fderiv

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem l2_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (U : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => g) g U := fun K _ _ m =>
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem l2_scale {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n) (hy : y ≠ 0) :
    0 < scaleToS H y ∧ H (proj H y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold proj scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private theorem l2_smooth {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) :
    ContDiffOn ℝ ∞ (scaleToS H) {y : V n | y ≠ 0} := fun y hy => by
  have h1 : ContDiffAt ℝ ∞ (fun z => Real.exp (-2 * aCoord H z)) y :=
    (contDiffAt_const.mul (contDiffAt_aCoord_proj H hH y hy).1).exp
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  rw [aCoord, show -2 * (-Real.log (scaleToS H z) / 2) = Real.log (scaleToS H z) by ring,
    Real.exp_log (l2_scale H hH z hz).1]

/-- Hamiltonian vector of a covector. -/
private noncomputable def l2ham {n : ℕ} (ℓ : V n →L[ℝ] ℝ) : V n := j0 (fun k => ℓ (Pi.single k 1))

private abbrev L2E (n : ℕ) : Type := (V n × ℝ) × (V n × ((V n →L[ℝ] ℝ) × (V n →L[ℝ] V n)))

private noncomputable def l2T {n : ℕ} (q : L2E n) : V n →L[ℝ] V n :=
  let y := q.1.1
  let r := q.1.2
  let x := q.2.1
  let ℓ := q.2.2.1
  let j := q.2.2.2
  let R : V n := (liouville x (l2ham ℓ))⁻¹ • l2ham ℓ
  let α : V n →L[ℝ] ℝ := (r / (2 * ℓ x)) • ℓ
  let β : V n →L[ℝ] ℝ := r • liouvilleCLM x
  α.smulRight (r⁻¹ • R) - β.smulRight ((2 : ℝ) • y) +
    j.comp (ContinuousLinearMap.id ℝ (V n) - α.smulRight ((2 : ℝ) • y) - β.smulRight (r⁻¹ • R))

private def l2W (n : ℕ) : Set (L2E n) :=
  {q | q.1.2 ≠ 0 ∧ q.2.2.1 q.2.1 ≠ 0 ∧ liouville q.2.1 (l2ham q.2.2.1) ≠ 0}

private theorem l2_j0 {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 fun k => ?_
  unfold j0
  split_ifs
  · exact (contDiff_apply ℝ ℝ _).neg
  · exact contDiff_apply ℝ ℝ _

private theorem l2_ham {n : ℕ} : ContDiff ℝ ∞ (l2ham : (V n →L[ℝ] ℝ) → V n) :=
  l2_j0.comp (contDiff_pi.2 fun k => contDiff_id.clm_apply contDiff_const)

private theorem l2_liou {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V n}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun q => liouville (f q) (g q)) := by
  have hj := contDiff_pi.1 (l2_j0.comp hf)
  have hg' := contDiff_pi.1 hg
  unfold liouville omega0 dot
  exact (ContDiff.sum fun k _ => (hj k).mul (hg' k)).div_const 2

private theorem l2_clm {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  have hj := contDiff_pi.1 (l2_j0 (n := n))
  unfold liouvilleCLM
  exact (ContDiff.sum fun k _ => (hj k).smul (contDiff_const (c := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k))).const_smul (1 / 2 : ℝ)

private theorem l2_T {n : ℕ} : IsOpen (l2W n) ∧ ContDiffOn ℝ ∞ (l2T : L2E n → V n →L[ℝ] V n) (l2W n) := by
  have hy : ContDiff ℝ ∞ (fun q : L2E n => q.1.1) := contDiff_fst.comp contDiff_fst
  have hr : ContDiff ℝ ∞ (fun q : L2E n => q.1.2) := contDiff_snd.comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun q : L2E n => q.2.1) := contDiff_fst.comp contDiff_snd
  have hl : ContDiff ℝ ∞ (fun q : L2E n => q.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hj : ContDiff ℝ ∞ (fun q : L2E n => q.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hh : ContDiff ℝ ∞ (fun q : L2E n => l2ham q.2.2.1) := l2_ham.comp hl
  have hli : ContDiff ℝ ∞ (fun q : L2E n => liouville q.2.1 (l2ham q.2.2.1)) := l2_liou hx hh
  have hlx : ContDiff ℝ ∞ (fun q : L2E n => q.2.2.1 q.2.1) := hl.clm_apply hx
  constructor
  · exact (isOpen_ne_fun hr.continuous continuous_const).inter
      ((isOpen_ne_fun hlx.continuous continuous_const).inter (isOpen_ne_fun hli.continuous continuous_const))
  have hR : ContDiffOn ℝ ∞ (fun q : L2E n => q.1.2⁻¹ • ((liouville q.2.1 (l2ham q.2.2.1))⁻¹ • l2ham q.2.2.1)) (l2W n) :=
    (hr.contDiffOn.inv fun q hq => hq.1).smul ((hli.contDiffOn.inv fun q hq => hq.2.2).smul hh.contDiffOn)
  have hα : ContDiffOn ℝ ∞ (fun q : L2E n => (q.1.2 / (2 * q.2.2.1 q.2.1)) • q.2.2.1) (l2W n) :=
    (hr.contDiffOn.div (contDiff_const.mul hlx).contDiffOn fun q hq => mul_ne_zero two_ne_zero hq.2.1).smul hl.contDiffOn
  have hβ : ContDiffOn ℝ ∞ (fun q : L2E n => q.1.2 • liouvilleCLM q.2.1) (l2W n) :=
    (hr.smul (l2_clm.comp hx)).contDiffOn
  have hY : ContDiffOn ℝ ∞ (fun q : L2E n => (2 : ℝ) • q.1.1) (l2W n) := (hy.const_smul (2 : ℝ)).contDiffOn
  have hsr : ∀ {f : L2E n → V n →L[ℝ] ℝ} {g : L2E n → V n}, ContDiffOn ℝ ∞ f (l2W n) → ContDiffOn ℝ ∞ g (l2W n) →
      ContDiffOn ℝ ∞ (fun q => (f q).smulRight (g q)) (l2W n) := fun hf hg => hf.smulRight hg
  exact ((hsr hα hR).sub (hsr hβ hY)).add
    (hj.contDiffOn.clm_comp ((contDiffOn_const.sub (hsr hα hY)).sub (hsr hβ hR)))

private theorem l2_hamVF {n : ℕ} (H : V n → ℝ) (x : V n) : l2ham (fderiv ℝ H x) = hamVF H x := by
  unfold l2ham hamVF grad
  rfl

private theorem l2_eq {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n) (y : V n) :
    Jtilde H J y = l2T ((y, scaleToS H y), (proj H y, (fderiv ℝ H (proj H y), J (proj H y)))) := by
  unfold Jtilde l2T reeb
  simp only [l2_hamVF]

private theorem l2_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n) (y : V n) (hy : y ≠ 0) :
    ((y, scaleToS H y), (proj H y, (fderiv ℝ H (proj H y), J (proj H y)))) ∈ l2W n := by
  obtain ⟨h1, h2⟩ := l2_scale H hH y hy
  have h3 := (reeb_spec H hH _ h2).1.ne'
  have h4 := (hH.2.2 _ h2).ne'
  rw [← l2_hamVF] at h3
  unfold l2W
  exact ⟨h1.ne', h4, h3⟩

private theorem tendstoCInftyLocOn_jtilde_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde (Hs k) (Js k)) (Jtilde H J) {y : V n | y ≠ 0} := by
  have hO : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  have hs := tendstoCInftyLocOn_scaleToS_of_level_tendsto H hH Hs hHs hconv
  have hp := (tendstoCInftyLocOn_proj_aCoord_of_level_tendsto H hH Hs hHs hconv).1
  have hpr : ∀ G : V n → ℝ, IsStrictlyStarShapedLevel G → ContDiffOn ℝ ∞ (proj G) {y : V n | y ≠ 0} := fun G hG y hy =>
    (contDiffAt_aCoord_proj G hG y hy).2.contDiffWithinAt
  have hsm : ∀ G : V n → ℝ, IsStrictlyStarShapedLevel G → ContDiff ℝ ∞ (fderiv ℝ G) := fun G hG =>
    hG.1.fderiv_right (by simp)
  have hfd : JHolomorphic.TendstoCInftyLocOn (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) Set.univ :=
    fun K hK hKc m => IteratedFDeriv.tendstoUniformlyOn_fderiv m (hconv K hK hKc (m + 1))
  have h1 := tendstoCInftyLocOn_comp hO isOpen_univ (fun k => proj (Hs k)) (proj H) (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H)
    (fun k => hpr _ (hHs k)) (hpr H hH) (fun k => (hsm _ (hHs k)).contDiffOn) (hsm H hH).contDiffOn
    (fun _ _ _ => trivial) (fun _ _ => trivial) hp hfd
  have h2 := tendstoCInftyLocOn_comp hO isOpen_univ (fun k => proj (Hs k)) (proj H) Js J
    (fun k => hpr _ (hHs k)) (hpr H hH) (fun k => (hJs k).1.contDiffOn) hJ.1.contDiffOn
    (fun _ _ _ => trivial) (fun _ _ => trivial) hp hJconv
  have s1 : ∀ G : V n → ℝ, IsStrictlyStarShapedLevel G → ContDiffOn ℝ ∞ (fun y => fderiv ℝ G (proj G y)) {y : V n | y ≠ 0} :=
    fun G hG => (hsm G hG).comp_contDiffOn (hpr G hG)
  have s2 : ∀ (G : V n → ℝ) (I : V n → V n →L[ℝ] V n), IsStrictlyStarShapedLevel G → ContDiff ℝ ∞ I →
      ContDiffOn ℝ ∞ (fun y => I (proj G y)) {y : V n | y ≠ 0} :=
    fun G I hG hI => hI.comp_contDiffOn (hpr G hG)
  have p1 := JHolomorphic.tendstoCInftyLocOn_prodMk hO _ _ _ _ (fun k => s1 _ (hHs k)) (s1 H hH)
    (fun k => s2 _ _ (hHs k) (hJs k).1) (s2 H J hH hJ.1) h1 h2
  have p2 := JHolomorphic.tendstoCInftyLocOn_prodMk hO _ _ _ _ (fun k => hpr _ (hHs k)) (hpr H hH)
    (fun k => (s1 _ (hHs k)).prodMk (s2 _ _ (hHs k) (hJs k).1)) ((s1 H hH).prodMk (s2 H J hH hJ.1)) hp p1
  have p3 := JHolomorphic.tendstoCInftyLocOn_prodMk hO (fun _ y => y) (fun y => y) _ _ (fun _ => contDiffOn_id) contDiffOn_id
    (fun k => l2_smooth _ (hHs k)) (l2_smooth H hH) (l2_const _ _) hs
  have s3 : ∀ (G : V n → ℝ) (I : V n → V n →L[ℝ] V n), IsStrictlyStarShapedLevel G → ContDiff ℝ ∞ I →
      ContDiffOn ℝ ∞ (fun y => ((y, scaleToS G y), (proj G y, (fderiv ℝ G (proj G y), I (proj G y))))) {y : V n | y ≠ 0} :=
    fun G I hG hI => (contDiffOn_id.prodMk (l2_smooth G hG)).prodMk ((hpr G hG).prodMk ((s1 G hG).prodMk (s2 G I hG hI)))
  have p4 := JHolomorphic.tendstoCInftyLocOn_prodMk hO _ _ _ _ (fun k => contDiffOn_id.prodMk (l2_smooth _ (hHs k)))
    (contDiffOn_id.prodMk (l2_smooth H hH))
    (fun k => (hpr _ (hHs k)).prodMk ((s1 _ (hHs k)).prodMk (s2 _ _ (hHs k) (hJs k).1)))
    ((hpr H hH).prodMk ((s1 H hH).prodMk (s2 H J hH hJ.1))) p3 p2
  have hfin := tendstoCInftyLocOn_comp hO l2_T.1 _ _ (fun _ => l2T) l2T (fun k => s3 _ _ (hHs k) (hJs k).1)
    (s3 H J hH hJ.1) (fun _ => l2_T.2) l2_T.2 (fun k y hy => l2_mem _ (hHs k) _ y hy) (fun y hy => l2_mem H hH J y hy) p4
    (l2_const _ _)
  have e1 : (fun k => Jtilde (Hs k) (Js k)) = fun k y => l2T ((y, scaleToS (Hs k) y),
      (proj (Hs k) y, (fderiv ℝ (Hs k) (proj (Hs k) y), Js k (proj (Hs k) y)))) := by
    funext k y; exact l2_eq _ _ y
  have e2 : Jtilde H J = fun y => l2T ((y, scaleToS H y), (proj H y, (fderiv ℝ H (proj H y), J (proj H y)))) := by
    funext y; exact l2_eq _ _ y
  rw [e1, e2]
  exact hfin

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde (Hs k) (Js k)) (Jtilde H J) {y : V n | y ≠ 0} :=
  tendstoCInftyLocOn_jtilde_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Convergence of the symplectization structures of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` and
`Js k → J` in `C^∞_loc`, with strictly star-shaped levels and compatible structures. Then `Jtilde (Hs k) (Js k) → Jtilde H J` in
`C^∞_loc(V n \ {0})`. -/
theorem tendstoCInftyLocOn_jtilde_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ) :
    JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde (Hs k) (Js k)) (Jtilde H J) {y : V n | y ≠ 0} := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
