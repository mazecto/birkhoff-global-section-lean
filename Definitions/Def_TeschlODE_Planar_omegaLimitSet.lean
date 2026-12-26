import Mathlib
import Definitions.Def_TeschlODE_Planar_flow

namespace TeschlODE.Planar

open Filter Topology

/-- Teschl, §6.3, p. 193: the `ω_σ`-limit set of `x` (`σ = true` is the book's `ω₊`,
`σ = false` its `ω₋`): the set of points `y ∈ M` for which there is a sequence of times
`t_k ∈ I_x` with `t_k → σ∞` and `Φ(t_k, x) → y`. It is empty unless `x` is `σ` complete, and
empty when `x ∉ M`. -/
def omegaLimitSet {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (M : Set (Fin n → ℝ)) (σ : Bool)
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ M ∧ ∃ u : ℕ → ℝ, (∀ k, u k ∈ lifetime f M x) ∧
    Tendsto u atTop (if σ then atTop else atBot) ∧
    Tendsto (fun k => flow f M (u k) x) atTop (𝓝 y)}

end TeschlODE.Planar
