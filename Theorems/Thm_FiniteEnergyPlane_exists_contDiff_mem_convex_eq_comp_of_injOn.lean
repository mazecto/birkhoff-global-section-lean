import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Theorems.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
import Theorems.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv
import Mathlib.Geometry.Manifold.PartitionOfUnity

section




namespace FiniteEnergyPlane

open Topology Filter Set
open scoped ContDiff Manifold

private theorem exists_contDiff_mem_convex_eq_comp_of_injOn_aux {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → E) (U : Set F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) (φ : F → G)
    (hφ : ContDiffOn ℝ ∞ φ U) (C : Set G) (hC : Convex ℝ C) (hφC : Set.MapsTo φ U C) (c₀ : G)
    (hc₀ : c₀ ∈ C) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ (∀ y, g y ∈ C) ∧ ∀ p ∈ K, g (f p) = φ p := by
  obtain ⟨O, W, ginv, -, hKO, hOU, hWo, hfOW, hgWO, hgf, -, hg, -⟩ :=
    exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv f U hU hf K hK hKU hinj hbij
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hLc : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  have hLW : f '' K ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩; exact hfOW (hKO hp)
  have hdisj : Disjoint Wᶜ (f '' K) :=
    Set.disjoint_left.2 fun y hy hyL => hy (hLW hyL)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    hWo.isClosed_compl hLc.isClosed hdisj (n := ⊤)
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχW : tsupport (χ : E → ℝ) ⊆ W := by
    intro y hy
    by_contra hyW
    exact (notMem_tsupport_iff_eventuallyEq.2 (hχ0.filter_mono (nhds_le_nhdsSet hyW))) hy
  have hWU : Set.MapsTo ginv W U := fun y hy => hOU (hgWO hy)
  have hh : ContDiffOn ℝ ∞ (fun y => φ (ginv y) - c₀) W :=
    (hφ.comp hg hWU).sub contDiffOn_const
  refine ⟨fun y => c₀ + χ y • (φ (ginv y) - c₀), ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_smul_of_tsupport_subset hWo hχ hχW hh)
  · intro y
    by_cases hy : y ∈ W
    · have ha : φ (ginv y) ∈ C := hφC (hWU hy)
      have h0 := (hχI y).1
      have h1 := (hχI y).2
      have := hC hc₀ ha (sub_nonneg.2 h1) h0 (by ring)
      convert this using 1
      simp only [smul_sub, sub_smul, one_smul]
      abel
    · have : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχW h)
      simp [this, hc₀]
  · intro p hp
    have h1 : χ (f p) = 1 := hχ1.self_of_nhdsSet (f p) ⟨p, hp, rfl⟩
    simp only [h1, one_smul, hgf p (hKO hp)]
    abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → E) (U : Set F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) (φ : F → G)
    (hφ : ContDiffOn ℝ ∞ φ U) (C : Set G) (hC : Convex ℝ C) (hφC : Set.MapsTo φ U C) (c₀ : G)
    (hc₀ : c₀ ∈ C) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ (∀ y, g y ∈ C) ∧ ∀ p ∈ K, g (f p) = φ p :=
  exists_contDiff_mem_convex_eq_comp_of_injOn_aux f U hU hf K hK hKU hinj hbij φ hφ C hC hφC c₀ hc₀

end

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Extension of convex-valued data off an embedded compact set. Let `E`, `F` be finite-dimensional
real normed spaces and `G` a real normed space. Let `U ⊆ F` be open and `f : F → E` smooth on `U`,
and let `K ⊆ U` be compact with `f` injective on `K` and `Df(p)` bijective for every `p ∈ K`. Let
`φ : F → G` be smooth on `U` with values in a convex set `C` on `U`, and let `c₀ ∈ C`. Then there is a
smooth `g : E → G` with values in `C` everywhere and `g (f p) = φ p` for every `p ∈ K`. -/
theorem exists_contDiff_mem_convex_eq_comp_of_injOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → E) (U : Set F)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) (φ : F → G)
    (hφ : ContDiffOn ℝ ∞ φ U) (C : Set G) (hC : Convex ℝ C) (hφC : Set.MapsTo φ U C) (c₀ : G)
    (hc₀ : c₀ ∈ C) :
    ∃ g : E → G, ContDiff ℝ ∞ g ∧ (∀ y, g y ∈ C) ∧ ∀ p ∈ K, g (f p) = φ p := by
  first
  | exact _root_.solution f U hU hf K hK hKU hinj hbij φ hφ C hC hφC c₀ hc₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
