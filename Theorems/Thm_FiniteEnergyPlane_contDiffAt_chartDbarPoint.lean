import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

section

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint Φ J` is smooth at `q` when `Φ` is smooth on an open set containing
`(q.1, q.2.1)` and `J` is smooth at `Φ (q.1, q.2.1)`. -/
private theorem solution (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    {O : Set (ℂ × V 1)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) (hq : (q.1, q.2.1) ∈ O)
    (hJ : ContDiffAt ℝ ∞ J (Φ (q.1, q.2.1))) : ContDiffAt ℝ ∞ (chartDbarPoint Φ J) q := by
  have hΦq : ContDiffAt ℝ ∞ Φ (q.1, q.2.1) := hΦ.contDiffAt (hO.mem_nhds hq)
  have hmn : (((⊤ : ℕ∞) : WithTop ℕ∞)) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first | simp | exact le_of_eq rfl | exact_mod_cast le_top
  have hDz : ContDiffAt ℝ ∞
      (fun q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1) => fderiv ℝ (fun z => Φ (z, q.2.1)) q.1) q := by
    apply ContDiffAt.fderiv (f := fun (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) z => Φ (z, q.2.1))
      (g := fun q => q.1) _ contDiffAt_fst hmn
    have h1 : ContDiffAt ℝ ∞
        (fun p : (ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) × ℂ => (p.2, p.1.2.1)) (q, q.1) := by
      fun_prop
    exact hΦq.comp (q, q.1) h1
  have hDw : ContDiffAt ℝ ∞
      (fun q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1) => fderiv ℝ (fun w => Φ (q.1, w)) q.2.1) q := by
    apply ContDiffAt.fderiv (f := fun (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) w => Φ (q.1, w))
      (g := fun q => q.2.1) _ (by fun_prop) hmn
    have h1 : ContDiffAt ℝ ∞
        (fun p : (ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) × V 1 => (p.1.1, p.2)) (q, q.2.1) := by
      fun_prop
    exact hΦq.comp (q, q.2.1) h1
  have hP : ContDiff ℝ ∞ (fun q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1) =>
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) q.2.2) :=
    (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).contDiff.comp (by fun_prop)
  have hPq := hP.contDiffAt (x := q)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1) => (q.1, q.2.1)) q := by fun_prop
  have hΦc : ContDiffAt ℝ ∞ (fun q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1) => Φ (q.1, q.2.1)) q :=
    hΦq.comp q h2
  have hJc := hJ.comp q hΦc
  unfold chartDbarPoint
  exact ((hDz.clm_apply contDiffAt_const).add (hDw.clm_apply (hPq.clm_apply contDiffAt_const))).add
    (hJc.clm_apply ((hDz.clm_apply contDiffAt_const).add
      (hDw.clm_apply (hPq.clm_apply contDiffAt_const))))

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint Φ J` is smooth at `q` when `Φ` is smooth on an open set containing
`(q.1, q.2.1)` and `J` is smooth at `Φ (q.1, q.2.1)`. -/
theorem contDiffAt_chartDbarPoint (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    {O : Set (ℂ × V 1)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) (hq : (q.1, q.2.1) ∈ O)
    (hJ : ContDiffAt ℝ ∞ J (Φ (q.1, q.2.1))) : ContDiffAt ℝ ∞ (chartDbarPoint Φ J) q := by
  first
  | exact _root_.solution Φ J hO hΦ q hq hJ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
