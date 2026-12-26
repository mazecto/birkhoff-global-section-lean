import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

section


open Filter Topology
open Filter Topology Asymptotics

private theorem tendsto_smul_sub_of_injective_partial_fderiv_aux {ι P E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {p : P} {a : E} (hf : ContDiffAt ℝ 1 f (p, a))
    (hinj : Function.Injective (fderiv ℝ (fun u => f (p, u)) a))
    {q : ι → P} {u v : ι → E} {c : ι → ℝ} {w : F}
    (hq : Tendsto q l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hw : Tendsto (fun n => c n • (f (q n, u n) - f (q n, v n))) l (𝓝 w)) :
    ∃ b : E, Tendsto (fun n => c n • (u n - v n)) l (𝓝 b) ∧
      fderiv ℝ (fun u => f (p, u)) a b = w := by
  set L := fderiv ℝ (fun u => f (p, u)) a with hL
  have hLe : L = (fderiv ℝ f (p, a)).comp (ContinuousLinearMap.inr ℝ P E) :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right p a)).fderiv
  have hs : HasStrictFDerivAt f (fderiv ℝ f (p, a)) (p, a) := hf.hasStrictFDerivAt (by simp)
  have ht : Tendsto (fun n => ((q n, u n), (q n, v n))) l (𝓝 ((p, a), (p, a))) :=
    (hq.prodMk_nhds hu).prodMk_nhds (hq.prodMk_nhds hv)
  have ho : (fun n => f (q n, u n) - f (q n, v n) - L (u n - v n)) =o[l] fun n => u n - v n := by
    have h := hs.isLittleO.comp_tendsto ht
    refine (h.congr_left ?_).trans_isBigO ?_
    · intro n; simp [hLe, Function.comp]
    · exact IsBigO.of_bound 1 (by simp [Prod.norm_def])
  obtain ⟨K, hK, hKL⟩ := (L : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hL' : (fun n => c n • (u n - v n)) =O[l] fun n => L (c n • (u n - v n)) :=
    IsBigO.of_bound K (Eventually.of_forall fun n => by
      simpa using hKL.le_mul_norm_sub (c n • (u n - v n)) 0)
  set r : ι → F := fun n => c n • (f (q n, u n) - f (q n, v n) - L (u n - v n))
  have hr : r =o[l] fun n => L (c n • (u n - v n)) :=
    ((isBigO_refl c l).smul_isLittleO ho).trans_isBigO hL'
  have hsum : ∀ n, c n • (f (q n, u n) - f (q n, v n)) = L (c n • (u n - v n)) + r n := by
    intro n; simp only [r, map_smul]; module
  have hr0 : Tendsto r l (𝓝 0) := by
    have h1 : r =o[l] fun n => L (c n • (u n - v n)) + r n := hr.trans_isBigO hr.right_isBigO_add'
    have h2 : (fun n => L (c n • (u n - v n)) + r n) =O[l] fun _ => (1 : ℝ) := by
      simp_rw [← hsum]; exact hw.isBigO_one ℝ
    exact (isLittleO_one_iff ℝ).1 (h1.trans_isBigO h2)
  have hLt : Tendsto (fun n => L (c n • (u n - v n))) l (𝓝 w) := by
    have := hw.sub hr0
    simpa [hsum] using this
  have hemb : IsClosedEmbedding L := (L : E →ₗ[ℝ] F).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨b, hb⟩ : w ∈ Set.range L := hemb.isClosed_range.mem_of_tendsto hLt
    (Eventually.of_forall fun n => ⟨_, rfl⟩)
  refine ⟨b, ?_, hb⟩
  rw [hemb.isInducing.tendsto_nhds_iff, hb]
  exact hLt

open ContDiffAt

private theorem solution {ι P E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {p : P} {a : E} (hf : ContDiffAt ℝ 1 f (p, a))
    (hinj : Function.Injective (fderiv ℝ (fun u => f (p, u)) a))
    {q : ι → P} {u v : ι → E} {c : ι → ℝ} {w : F}
    (hq : Tendsto q l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hw : Tendsto (fun n => c n • (f (q n, u n) - f (q n, v n))) l (𝓝 w)) :
    ∃ b : E, Tendsto (fun n => c n • (u n - v n)) l (𝓝 b) ∧
      fderiv ℝ (fun u => f (p, u)) a b = w :=
  tendsto_smul_sub_of_injective_partial_fderiv_aux hf hinj hq hu hv hw

end

open Filter Topology

/-- Rescaled differences in a parametrized family. Let `f : P × E → F` be `C¹` at `(p, a)`, with `E`
finite dimensional and `D(f(p, ·))(a)` injective. If `pₙ → p`, `uₙ → a`, `vₙ → a` and the rescaled
differences `cₙ • (f(pₙ, uₙ) - f(pₙ, vₙ))` converge to `w`, then `cₙ • (uₙ - vₙ)` converges to some `b`
with `D(f(p, ·))(a) b = w`. -/
theorem ContDiffAt.tendsto_smul_sub_of_injective_partial_fderiv {ι P E F : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {p : P} {a : E} (hf : ContDiffAt ℝ 1 f (p, a))
    (hinj : Function.Injective (fderiv ℝ (fun u => f (p, u)) a))
    {q : ι → P} {u v : ι → E} {c : ι → ℝ} {w : F}
    (hq : Tendsto q l (𝓝 p)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hw : Tendsto (fun n => c n • (f (q n, u n) - f (q n, v n))) l (𝓝 w)) :
    ∃ b : E, Tendsto (fun n => c n • (u n - v n)) l (𝓝 b) ∧
      fderiv ℝ (fun u => f (p, u)) a b = w := by
  first
  | exact _root_.solution hf hinj hq hu hv hw
  | (apply _root_.solution <;> assumption)
