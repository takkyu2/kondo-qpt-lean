module

public import Kondo.CWalkTwice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

open Trinomial (loops paths)
variable [NeZero N]

theorem even_two (hn : 2*n < N) (i : ZMod N) :
    (∑ j : ZMod N, ‖root i^2+root j^2‖^(2*n)) = N * Trinomial.bin (2*n) n := by
  rw [even_expand hn]
  simp only [norm_pow,root_norm,one_pow,mul_one,Trinomial.bin]
  congr 1
  exact_mod_cast Nat.sum_range_choose_sq n

theorem even_three (hn : 2*n < N) (i : ZMod N) :
    (∑ j : ZMod N, ∑ k : ZMod N, ‖root i^2+root j^2+root k^2‖^(2*n)) =
      (N:ℝ)^2 * loops n := by
  simp only [even_expand hn,← Finset.mul_sum]
  rw [sum_comm,sq (N:ℝ),mul_assoc,loops]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have ht : 2*k < N := by rw [mem_range] at hk; omega
  rw [← Finset.mul_sum,even_two ht,paths]
  ring

def wave (k : Cube m) : ℂ := -(root (k 0)^2+root (k 1)^2+root (k 2)^2)

theorem integral (hn : 2*n < 4*m+6) :
    (∑ k : Cube m, ‖wave k‖^(2*n)) =
      (Fintype.card (Cube m) : ℝ)*loops n := by
  have he (k : CubeFreq m) : wave (grid m k) =
      -(root k.1^2+root k.2.1^2+root k.2.2^2) := rfl
  rw [← Equiv.sum_comp (grid m) (fun k => ‖wave k‖^(2*n)),← Fintype.card_congr (grid m)]
  simp only [CubeFreq,Fintype.sum_prod_type,he,norm_neg,even_three hn,
    Fintype.card_prod,Period,ZMod.card,Nat.cast_mul,sum_const,card_univ,nsmul_eq_mul]
  ring

end CWalk

end Kondo
