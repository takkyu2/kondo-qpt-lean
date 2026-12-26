module

public import Kondo.AbsMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Fold

variable {v w : Config V → ℝ} {i j : V} {s t p q : Bits V}

/-- Retain a single electronic matrix of X and a single spin vector of Y. -/
def freeze (s p q : Bits V) (X Y : ArrayM V) : ArrayM V :=
  fun t => Y t p q • X s

theorem side_zero (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) (s t : Bits V) :
    side o J 0 u s = side o J 0 u t := by
  simp [side,shift]

theorem freeze_action (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) (s p q : Bits V)
    (X Y : ArrayM V) :
    action o J 0 u (freeze s p q X Y) = freeze s p q (action o J 0 u X) Y := by
  funext t
  simp only [action,zero_div,zero_smul,sum_const_zero,sub_zero,freeze,repel,
    side_zero o J u t s,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,Finset.smul_sum]
  simp only [smul_smul]
  simp only [mul_comm u]

end Fold

end Kondo
