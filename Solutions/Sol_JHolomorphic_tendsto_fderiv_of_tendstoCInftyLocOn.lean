import Definitions.Def_JHolomorphic_Setting
import Mathlib



namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

theorem jt_i {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O)
    (f : ℕ → X → Y) (g : X → Y) (hg : ContDiffOn ℝ ∞ g O) (hfg : TendstoCInftyLocOn f g O)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (x : ι → X) (x₀ : X) (hx₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀))
    (m : ℕ) : Tendsto (fun i => iteratedFDeriv ℝ m (f (κ i)) (x i)) l (𝓝 (iteratedFDeriv ℝ m g x₀)) := by
  haveI : ProperSpace X := FiniteDimensional.proper_real _
  have h0 := hg.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top) hO.uniqueDiffOn
  have hc : ContinuousAt (iteratedFDeriv ℝ m g) x₀ :=
    (h0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m hO hx).symm)).continuousAt (hO.mem_nhds hx₀)
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx₀)
  refine tendsto_comp_of_locally_uniform_limit (F := fun i => iteratedFDeriv ℝ m (f (κ i)))
    (f := iteratedFDeriv ℝ m g) hc hx ?_
  intro u hu
  exact ⟨Metric.closedBall x₀ r, Metric.closedBall_mem_nhds _ hr,
    hκ.eventually (hfg _ hrO (isCompact_closedBall _ r) m u hu)⟩

theorem tendsto_fderiv_of_tendstoCInftyLocOn_aux {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O)
    (f : ℕ → X → Y) (g : X → Y) (hg : ContDiffOn ℝ ∞ g O) (hfg : TendstoCInftyLocOn f g O)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (x : ι → X) (x₀ : X) (hx₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => f (κ i) (x i)) l (𝓝 (g x₀)) ∧
      Tendsto (fun i => fderiv ℝ (f (κ i)) (x i)) l (𝓝 (fderiv ℝ g x₀)) := by
  have h := jt_i hO f g hg hfg l κ hκ x x₀ hx₀ hx
  constructor
  · have h2 := ((continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _).comp (h 0)
    simpa [Function.comp_def] using h2
  · have h2 := ((continuousMultilinearCurryFin1 ℝ X Y).continuous.tendsto _).comp (h 1)
    have key : ∀ (f : X → Y) (y : X),
        continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
      intro f y
      ext v
      rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
      rfl
    simpa only [Function.comp_def, key] using h2

end JHolomorphic

open JHolomorphic

open Filter Topology Set
open scoped ContDiff

theorem solution {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O)
    (f : ℕ → X → Y) (g : X → Y) (hg : ContDiffOn ℝ ∞ g O) (hfg : TendstoCInftyLocOn f g O)
    (l : Filter ι) (κ : ι → ℕ) (hκ : Tendsto κ l atTop) (x : ι → X) (x₀ : X) (hx₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => f (κ i) (x i)) l (𝓝 (g x₀)) ∧
      Tendsto (fun i => fderiv ℝ (f (κ i)) (x i)) l (𝓝 (fderiv ℝ g x₀)) :=
  tendsto_fderiv_of_tendstoCInftyLocOn_aux hO f g hg hfg l κ hκ x x₀ hx₀ hx
