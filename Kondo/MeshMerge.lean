module

public import Kondo.MeshKron
public import Kondo.MeshScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A B : Matrix I I ℝ} {H K : Matrix V V ℝ} {r : ℝ}

def merge (A : Matrix I I ℝ) (H : Matrix V V ℝ) := along V A + across I H

theorem merge_peak (p : Peak A B) (q : Peak H K) : Peak (merge A H) (along V B) :=
  (lift_peak p V).add (space_peak q I)

theorem merge_space (p : Peak A B) (q : Peak H K) : Peak (merge A H) (across I K) :=
  (lift_peak p V).add_right (space_peak q I)

theorem merge_left (ha : B*A=A*B) (H : Matrix V V ℝ) :
    along V B * merge A H = merge A H * along V B := by
  rw [merge,mul_add,add_mul,axes_comm]
  simp only [along,← mul_kronecker_mul,ha]

theorem merge_right (hk : K*H=H*K) (A : Matrix I I ℝ) :
    across I K * merge A H = merge A H * across I K := by
  rw [merge,mul_add,add_mul,axes_comm]
  simp only [across,← mul_kronecker_mul,hk]

omit [Fintype I] [Fintype V] in
theorem merge_sym (ha : Aᵀ=A) (hh : Hᵀ=H) : (merge A H)ᵀ = merge A H := by
  rw [merge,transpose_add,along_trans,across_trans,ha,hh]

theorem green_sym (ha : Aᵀ=A) (r : ℝ) : (green A r)ᵀ = green A r := by
  rw [green,transpose_nonsing_inv,mass,transpose_add,transpose_smul,transpose_one,ha]

end Mesh

end Kondo
