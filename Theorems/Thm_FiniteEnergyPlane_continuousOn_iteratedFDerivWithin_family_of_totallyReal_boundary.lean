import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.Thm_FiniteEnergyPlane_tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary
import Mathlib.Topology.UniformSpace.HeineCantor

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary_aux {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [PseudoMetricSpace P]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set P) (u : P × ℂ → E) (hu : ContinuousOn u (I ×ˢ closedBall 0 1))
    (hu1 : ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => u (τ, z)) (closedBall 0 1))
    (hu' : ContinuousOn (fun p : P × ℂ => fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1))
    (hmaps : Set.MapsTo u (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => u (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, u (τ, z) ∈ f '' K) (a : ℕ) :
    ContinuousOn (fun p : P × ℂ =>
      iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1) := by
  have hDu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  have hDc : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  intro p hp
  -- parameters near `p.1` have uniformly bounded gradient
  obtain ⟨V, hV, hVb⟩ := hDc.mem_uniformity_of_prod
    (f := fun τ z => fderivWithin ℝ (fun z => u (τ, z)) (closedBall 0 1) z) (s := I) (q := p.1)
    hu' hp.1 (Metric.dist_mem_uniformity one_pos)
  obtain ⟨B, hB⟩ := hDc.exists_bound_of_continuousOn
    ((hu1 p.1 hp.1).continuousOn_fderivWithin hDu le_rfl)
  refine tendsto_iff_seq_tendsto.2 fun q hq => ?_
  have hq' : Tendsto q atTop (𝓝 p) := hq.mono_right nhdsWithin_le_nhds
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝[I] p.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto p).comp hq', ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hq).2] with n hn using hn.1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_nhdsWithin_iff.1 hq).2).and (hq1.eventually_mem hV))
  rw [← tendsto_add_atTop_iff_nat N]
  have hmem : ∀ n, q (n + N) ∈ I ×ˢ closedBall (0 : ℂ) 1 := fun n => (hN _ (Nat.le_add_left _ _)).1
  have hgr : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun z => u ((q (n + N)).1, z)) z‖ ≤ B + 1 := by
    intro n z hz
    have hzD := ball_subset_closedBall hz
    have h1 := hVb _ (hN _ (Nat.le_add_left N n)).2 z hzD
    have h2 := hB z hzD
    rw [← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]
    have h3 : dist (fderivWithin ℝ (fun z => u ((q (n + N)).1, z)) (closedBall 0 1) z)
      (fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) z) < 1 := h1
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (fderivWithin ℝ (fun z => u ((q (n + N)).1, z)) (closedBall 0 1) z)
      (fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) z)
    linarith
  have hunif : TendstoUniformlyOn (fun n z => u ((q (n + N)).1, z)) (fun z => u (p.1, z)) atTop
      (closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨W, hW, hWb⟩ := hDc.mem_uniformity_of_prod (f := fun τ z => u (τ, z)) (s := I)
      (q := p.1) hu hp.1 (Metric.dist_mem_uniformity hε)
    filter_upwards [((tendsto_add_atTop_iff_nat N).2 hq1).eventually_mem hW] with n hn z hz
    rw [dist_comm]; exact hWb _ hn z hz
  obtain ⟨hvs, hconv⟩ := tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary J O hJ f U
    hU hf hfinj hfimm K hK hKU htr (fun n z => u ((q (n + N)).1, z)) (fun z => u (p.1, z))
    (fun n => hu1 _ (hmem n).1) (fun n => hhol _ (hmem n).1)
    (fun n z hz => hmaps (Set.mk_mem_prod (hmem n).1 hz)) (fun n => hbd _ (hmem n).1)
    (fun z hz => hmaps (Set.mk_mem_prod hp.1 hz)) hunif (B + 1) hgr a
  have hcont : ContinuousWithinAt
      (iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1)) (closedBall 0 1) p.2 :=
    hvs.continuousOn_iteratedFDerivWithin (by exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)) hDu p.2 hp.2
  have hq2 : Tendsto (fun n => (q (n + N)).2) atTop (𝓝[closedBall 0 1] p.2) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto p).comp
      ((tendsto_add_atTop_iff_nat N).2 hq'), Eventually.of_forall fun n => (hmem n).2⟩
  have hlim := hcont.tendsto.comp hq2
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv (ε / 2) (half_pos hε))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_of_max_le_left hn)
  have h2 := hN2 n (le_of_max_le_right hn) _ (hmem n).2
  rw [dist_comm] at h2
  calc _ ≤ _ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [PseudoMetricSpace P]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set P) (u : P × ℂ → E) (hu : ContinuousOn u (I ×ˢ closedBall 0 1))
    (hu1 : ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => u (τ, z)) (closedBall 0 1))
    (hu' : ContinuousOn (fun p : P × ℂ => fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1))
    (hmaps : Set.MapsTo u (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => u (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, u (τ, z) ∈ f '' K) (a : ℕ) :
    ContinuousOn (fun p : P × ℂ =>
      iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1) :=
  continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr I u hu hu1 hu' hmaps hhol hbd a

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Continuous dependence of all derivatives in a family of holomorphic disks. Let `J` be an almost
complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on an open
`U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `u τ`,
`τ ∈ I`, be a family of maps of the closed unit disk `D` into `O`, `C¹` on `D`, `J`-holomorphic on the
open disk and mapping the unit circle into `f(K)`, such that `u` and its `z`-derivative within `D` are
continuous on `I × D`. Then the `z`-derivatives within `D` of every order are continuous on `I × D`. -/
theorem continuousOn_iteratedFDerivWithin_family_of_totallyReal_boundary {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [PseudoMetricSpace P]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (I : Set P) (u : P × ℂ → E) (hu : ContinuousOn u (I ×ˢ closedBall 0 1))
    (hu1 : ∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => u (τ, z)) (closedBall 0 1))
    (hu' : ContinuousOn (fun p : P × ℂ => fderivWithin ℝ (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1))
    (hmaps : Set.MapsTo u (I ×ˢ closedBall 0 1) O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => u (τ, z)))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, u (τ, z) ∈ f '' K) (a : ℕ) :
    ContinuousOn (fun p : P × ℂ =>
      iteratedFDerivWithin ℝ a (fun z => u (p.1, z)) (closedBall 0 1) p.2)
      (I ×ˢ closedBall 0 1) := by
  first
  | exact _root_.solution J O hJ f U hU hf hfinj hfimm K hK hKU htr I u hu hu1 hu' hmaps hhol hbd a
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
