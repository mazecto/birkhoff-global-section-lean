import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

section


namespace Fol

section
open MeasureTheory Metric Filter Topology BoundedContinuousFunction
open scoped ENNReal
variable {X F G : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- multiplication -/
private lemma mu_mem (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ) : MemLp (fun x => b x ((g : X → F) x)) p μ := by
  refine (Lp.memLp g).of_le_mul (c := ‖b‖) ?_ (Eventually.of_forall fun x => ?_)
  · exact (ContinuousLinearMap.apply ℝ G).flip.aestronglyMeasurable_comp₂ (b.continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable g)
  · exact ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _))

private noncomputable def mu (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ) : Lp G p μ := (mu_mem b g).toLp _

private lemma mu_coe (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ) : (mu b g : X → G) =ᵐ[μ] fun x => b x ((g : X → F) x) :=
  (mu_mem b g).coeFn_toLp

private lemma mu_bilin : IsBoundedBilinearMap ℝ (fun q : (X →ᵇ (F →L[ℝ] G)) × Lp F p μ => mu q.1 q.2) where
  add_left b b' g := by
    refine Lp.ext ?_
    filter_upwards [mu_coe (b + b') g, mu_coe b g, mu_coe b' g, Lp.coeFn_add (mu b g) (mu b' g)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; rfl
  smul_left c b g := by
    refine Lp.ext ?_
    filter_upwards [mu_coe (c • b) g, mu_coe b g, Lp.coeFn_smul c (mu b g)] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2]; rfl
  add_right b g g' := by
    refine Lp.ext ?_
    filter_upwards [mu_coe b (g + g'), mu_coe b g, mu_coe b g', Lp.coeFn_add (mu b g) (mu b g'),
      Lp.coeFn_add g g'] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, map_add]
  smul_right c b g := by
    refine Lp.ext ?_
    filter_upwards [mu_coe b (c • g), mu_coe b g, Lp.coeFn_smul c (mu b g), Lp.coeFn_smul c g] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, map_smul]
  bound := ⟨1, one_pos, fun b g => by
    rw [one_mul]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [mu_coe b g] with x h1
    rw [h1]
    exact ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _))⟩
end

end Fol

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal

/-- **Bounded continuous operator-valued functions act on `L^p`.** For `1 ≤ p ≤ ∞` there is a bounded
bilinear map `m` which sends a bounded continuous `b : X → L(F, G)` and `g ∈ L^p(μ; F)` to the class in
`L^p(μ; G)` of `x ↦ b x (g x)`. -/
private theorem solution {X F G : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ m : (X →ᵇ (F →L[ℝ] G)) × Lp F p μ → Lp G p μ, IsBoundedBilinearMap ℝ m ∧
      ∀ (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ), ∀ᵐ x ∂μ, m (b, g) x = b x (g x) := by
  exact ⟨fun q => Fol.mu q.1 q.2, Fol.mu_bilin, fun b g => Fol.mu_coe b g⟩

end

namespace BoundedMultiplier

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal

/-- **Bounded continuous operator-valued functions act on `L^p`.** For `1 ≤ p ≤ ∞` there is a bounded
bilinear map `m` which sends a bounded continuous `b : X → L(F, G)` and `g ∈ L^p(μ; F)` to the class in
`L^p(μ; G)` of `x ↦ b x (g x)`. -/
theorem exists_isBoundedBilinearMap_lp {X F G : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ m : (X →ᵇ (F →L[ℝ] G)) × Lp F p μ → Lp G p μ, IsBoundedBilinearMap ℝ m ∧
      ∀ (b : X →ᵇ (F →L[ℝ] G)) (g : Lp F p μ), ∀ᵐ x ∂μ, m (b, g) x = b x (g x) := by
  first
  | exact _root_.solution μ p
  | (apply _root_.solution <;> assumption)

end BoundedMultiplier
