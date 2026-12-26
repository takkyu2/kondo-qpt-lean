module

public import Kondo.TrailPressure
public import Kondo.TrailFree

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Polymer

theorem press_field (m : Mild o J g u a) {f : V → ℝ} (hf : faint f) :
    press o J g u a f ≤ press o J g u a 0 + 12 * ∑ i, |f i| := by
  have hA := H_trans o J g u m.sym
  apply press_le m hf
  have h := (free_center m hf).congr (slabHeat (H o J g u) (a/2))
  rw [slabHeat_t hA,← slab_undress o hA,mul_smul_comm,mul_one,smul_mul_assoc,
    slabHeat_eq,← normalized_zero o hA] at h
  rw [add_comm,Real.exp_add,← smul_smul]
  exact h.trans ((press_bound m faint_zero).scale (Real.exp_pos _).le)

end Growth

end Kondo
