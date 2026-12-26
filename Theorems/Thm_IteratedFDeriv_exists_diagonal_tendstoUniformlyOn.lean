import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.ProperSpace

theorem IteratedFDeriv.exists_diagonal_tendstoUniformlyOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (fk : ℕ → E → F) (g : ℕ → ℕ → E → F)
    (hf : ∀ m : ℕ, ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (fk k)) (iteratedFDeriv ℝ m f) Filter.atTop K)
    (hg : ∀ k m : ℕ, ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (g k j)) (iteratedFDeriv ℝ m (fk k))
        Filter.atTop K) :
    ∃ φ : ℕ → ℕ, ∀ m : ℕ, ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (g k (φ k))) (iteratedFDeriv ℝ m f)
        Filter.atTop K := by sorry
