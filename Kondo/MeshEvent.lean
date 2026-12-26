module

public import Kondo.MeshError
public import Kondo.MeshInverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {m n : ℕ} {dt T s : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem small_sum {V : Type} [Fintype V] (w : V → ℝ → ℝ)
    (h : ∀ k, Tendsto (w k) (𝓝[≠] 0) (𝓝 0)) :
    ∀ᶠ d in 𝓝[≠] (0:ℝ), (Fintype.card V:ℝ) * (∑ k, w k d) ≤ 1 := by
  have hp : Tendsto (fun d => (Fintype.card V:ℝ) * (∑ k, w k d)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_finsetSum univ (fun k _ => h k)).const_mul (Fintype.card V:ℝ)
  exact (hp.eventually_lt_const zero_lt_one).mono fun _ h => h.le

theorem fine_grid (E : Levels (oneBody (cubeJ m))) (ht : 0 < T) :
    ∀ᶠ d in 𝓝[≠] (0:ℝ), (∀ k, Near d (E.e k)) ∧
      ∀ (n : ℕ) [NeZero n], 0 < d → (n:ℝ)*d = 1/T →
        Ready (clockD m n d) (hop m n) (actual E n d T) d := by
  filter_upwards [small_sum _ (fun k => err_limit (1/T) (E.e k)),
    small_sum _ (fun k => lag_limit (1/T) (E.e k)),
    Filter.eventually_all.mpr (fun k => near_limit (no_zero E k))] with d he hl hn
  exact ⟨hn,fun n _ hd ht' => actual_ready E ht hd ht' he hl⟩

end Mesh

end Kondo
