import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DbarRegularity

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ContDiff

/-- Stein, *Singular Integrals*, Chapter I, § 3.2, Theorem 4 (p. 17): for a non-negative integrable
`f` on `ℝ^d` (`d ≥ 1`) and `α > 0` there is a decomposition `ℝ^d = F ∪ Ω`, `F ∩ Ω = ∅`, with
`f ≤ α` almost everywhere on `F` and `Ω` a union of closed cubes `Q_k` with pairwise disjoint
interiors such that `α < (1 / |Q_k|) ∫_{Q_k} f ≤ 2^d α` for every `k`. -/
theorem calderonZygmund_decomposition {d : ℕ} (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (α : ℝ) (hα : 0 < α) :
    ∃ (F Ω : Set (EuclideanSpace ℝ (Fin d))) (ι : Type) (_ : Countable ι)
      (a : ι → EuclideanSpace ℝ (Fin d)) (s : ι → ℝ),
      F ∪ Ω = Set.univ ∧ Disjoint F Ω ∧
      (∀ᵐ x, x ∈ F → f x ≤ α) ∧
      Ω = ⋃ k, closedCube (a k) (s k) ∧
      (∀ k, 0 < s k) ∧
      Pairwise (fun k l => Disjoint (interior (closedCube (a k) (s k)))
        (interior (closedCube (a l) (s l)))) ∧
      ∀ k, α < (∫ x in closedCube (a k) (s k), f x) / (volume (closedCube (a k) (s k))).toReal ∧
        (∫ x in closedCube (a k) (s k), f x) / (volume (closedCube (a k) (s k))).toReal
          ≤ 2 ^ d * α := by sorry

end DbarRegularity
