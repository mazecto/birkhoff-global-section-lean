import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendsto_halfDisk
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Sequences

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem aprl_tendstoCInftyLocOn_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : JHolomorphic.TendstoCInftyLocOn F f O) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    JHolomorphic.TendstoCInftyLocOn (fun k => F (σ k)) f O := by
  intro K hK hc m
  have := h K hK hc m
  rw [Metric.tendstoUniformlyOn_iff] at this ⊢
  exact fun e he => hσ.eventually (this e he)

private theorem aprl_tendstoUniformlyOn_of_subseq {X Y : Type*} [PseudoMetricSpace Y] (F : ℕ → X → Y)
    (f : X → Y) (S : Set X)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ σ₂ : ℕ → ℕ, StrictMono σ₂ ∧
      TendstoUniformlyOn (fun k => F (σ (σ₂ k))) f atTop S) :
    TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨σ₂, -, hT⟩ := h σ hσ
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.1 hT) e he).exists
  exact hσP (σ₂ k) hk

private theorem tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound_aux {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ z ∈ D, Tendsto (fun ν => u ν z) atTop (𝓝 (v z))) →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun ν => iteratedFDerivWithin ℝ m (u ν) D) (iteratedFDerivWithin ℝ m v D) atTop K := by
  intro D D₀ hu hhol hmaps hb hC hlim
  obtain ⟨C, hC⟩ := hC
  have key : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ σ₂ : ℕ → ℕ, StrictMono σ₂ ∧ ContDiffOn ℝ ∞ v D ∧
      ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (u (σ (σ₂ k))) D) (iteratedFDerivWithin ℝ m v D)
        atTop K := by
    intro σ hσ
    obtain ⟨φ, hφ, V, hVs, -, -, hVc⟩ := exists_subseq_tendsto_halfDisk J (fun k => Jν (σ k)) O K₀
      hJ (fun k => hJν _) (aprl_tendstoCInftyLocOn_comp Jν J O hconv σ hσ.tendsto_atTop) L hL hK₀
      hK₀O (fun k => u (σ k)) (fun k => hu _) (fun k => hhol _) (fun k => hmaps _)
      (fun k => hb _) ⟨C, fun k => hC _⟩
    have hVeq : EqOn V v D := fun z hz => by
      have h0 := (hVc {z} (singleton_subset_iff.2 hz) isCompact_singleton 0).tendsto_at
        (mem_singleton z)
      have hc := (continuousMultilinearCurryFin0 ℝ ℂ E).continuous
      have h1 : Tendsto (fun k => u (σ (φ k)) z) atTop (𝓝 (V z)) := by
        simpa [iteratedFDerivWithin_zero_eq_comp, Function.comp_def] using (hc.tendsto _).comp h0
      exact tendsto_nhds_unique h1
        ((hlim z hz).comp (hσ.tendsto_atTop.comp hφ.tendsto_atTop))
    refine ⟨φ, hφ, hVs.congr fun z hz => (hVeq hz).symm, fun K hK hKc m => ?_⟩
    exact (hVc K hK hKc m).congr_right fun x hx => iteratedFDerivWithin_congr hVeq (hK hx) m
  refine ⟨(key id strictMono_id).choose_spec.2.1, fun K hK hKc m => ?_⟩
  refine aprl_tendstoUniformlyOn_of_subseq _ _ _ fun σ hσ => ?_
  obtain ⟨σ₂, hσ₂, -, h⟩ := key σ hσ
  exact ⟨σ₂, hσ₂, h K hK hKc m⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ z ∈ D, Tendsto (fun ν => u ν z) atTop (𝓝 (v z))) →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun ν => iteratedFDerivWithin ℝ m (u ν) D) (iteratedFDerivWithin ℝ m v D) atTop K :=
  tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound_aux J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O u v

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Pointwise convergence of pseudoholomorphic half-disks with bounded first derivatives is `C^∞_loc`
convergence. Let `J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a
finite-dimensional space `E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`.
Put `D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with values in a
fixed compact `K₀ ⊆ O`, with `u_ν(z) ∈ L` for real `z`, and with uniformly bounded first derivative. If
`u_ν → v` pointwise on `D⁺`, then `v` is `C^∞` on `D⁺` and every derivative of `u_ν` within `D⁺`
converges to that of `v`, uniformly on compact subsets of `D⁺`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    (∀ z ∈ D, Tendsto (fun ν => u ν z) atTop (𝓝 (v z))) →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K → ∀ m : ℕ, TendstoUniformlyOn
      (fun ν => iteratedFDerivWithin ℝ m (u ν) D) (iteratedFDerivWithin ℝ m v D) atTop K := by
  first
  | exact _root_.solution J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O u v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
