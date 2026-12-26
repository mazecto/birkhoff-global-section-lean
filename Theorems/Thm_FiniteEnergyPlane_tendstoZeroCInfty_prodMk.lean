import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

section


open scoped ContDiff

namespace FiniteEnergyPlane

private theorem tendstoZeroCInfty_fderiv_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : TendstoZeroCInfty f) : TendstoZeroCInfty (fderiv ℝ f) := by
  obtain ⟨⟨s₀, hs⟩, hd⟩ := hf
  refine ⟨⟨s₀, hs.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)⟩, fun m e he => ?_⟩
  obtain ⟨s₁, h1⟩ := hd (m + 1) e he
  exact ⟨s₁, fun s hs t => by rw [norm_iteratedFDeriv_fderiv]; exact h1 s hs t⟩

private theorem tendstoZeroCInfty_prodMk_aux {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    (hf : TendstoZeroCInfty f) (hg : TendstoZeroCInfty g) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => (f p, g p)) := by
  obtain ⟨⟨a, ha⟩, hf'⟩ := hf
  obtain ⟨⟨b, hb⟩, hg'⟩ := hg
  have hU : IsOpen (Set.Ioi (max a b) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hsa : Set.Ioi (max a b) ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi a ×ˢ Set.univ :=
    Set.prod_mono (Set.Ioi_subset_Ioi (le_max_left _ _)) le_rfl
  have hsb : Set.Ioi (max a b) ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi b ×ˢ Set.univ :=
    Set.prod_mono (Set.Ioi_subset_Ioi (le_max_right _ _)) le_rfl
  refine ⟨⟨max a b, (ha.mono hsa).prodMk (hb.mono hsb)⟩, fun m e he => ?_⟩
  obtain ⟨s1, h1⟩ := hf' m e he
  obtain ⟨s2, h2⟩ := hg' m e he
  refine ⟨max (max s1 s2) (max a b + 1), fun s hs t => ?_⟩
  have hmem : (s, t) ∈ Set.Ioi (max a b) ×ˢ (Set.univ : Set ℝ) :=
    ⟨by simp only [Set.mem_Ioi]; linarith [le_max_right (max s1 s2) (max a b + 1)], trivial⟩
  have hfa : ContDiffAt ℝ ∞ f (s, t) := (ha.mono hsa).contDiffAt (hU.mem_nhds hmem)
  have hga : ContDiffAt ℝ ∞ g (s, t) := (hb.mono hsb).contDiffAt (hU.mem_nhds hmem)
  rw [iteratedFDeriv_prodMk hfa hga (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (h1 s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs) t)
    (h2 s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) t)

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    (hf : TendstoZeroCInfty f) (hg : TendstoZeroCInfty g) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => (f p, g p)) :=
  tendstoZeroCInfty_prodMk_aux hf hg

end

namespace FiniteEnergyPlane

/-- If `f → 0` and `g → 0` in `C^∞` on the end, then so does the pair `(f, g)`. -/
theorem tendstoZeroCInfty_prodMk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    (hf : TendstoZeroCInfty f) (hg : TendstoZeroCInfty g) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => (f p, g p)) := by
  first
  | exact _root_.solution hf hg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
