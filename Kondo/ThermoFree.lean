module

public import Kondo.WarmRate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

def free (A : Op V) (T : ℝ) := -T*Real.log (trace (heat A T))

theorem positive (ha : Aᵀ = A) (T : ℝ) : 0 < trace (heat A T) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  rw [← L.trace_rep,L.heat_rep,trace_diagonal]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem reflect_free (ha : Aᵀ = A) (hb : Bᵀ = B) (hx : Xᵀ = X) (ht : 0 < T)
    (hh : trace (heat X T)^2 ≤ trace (heat A T) * trace (heat B T)) :
    free A T + free B T ≤ 2*free X T := by
  have hp := Real.log_le_log (pow_pos (positive hx T) 2) hh
  rw [Real.log_pow,Real.log_mul (positive ha T).ne' (positive hb T).ne'] at hp
  push_cast at hp
  unfold free
  linarith only [mul_le_mul_of_nonneg_left hp ht.le]

end Thermo

end Kondo
