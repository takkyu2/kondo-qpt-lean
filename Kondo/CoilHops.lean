module

public import Kondo.CoilOrbit
public import Kondo.CoilBalance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


theorem two (hn : n+2<N) :
    ((n:ℂ)+1)*(B N n 2 0-B N n 0 0) = 9*A N (n+1) 1 0 := by
  have h := balance n 1 (by omega : n+1+1<N) 0
  simpa only [Nat.cast_one,mul_one,sub_self,neg_zero,one_add_one_eq_two,A,B] using h.symm

theorem three (hn : n+3<N) :
    ((n:ℂ)+1)*(B N n 3 (-1)-B N n 1 1) = 18*A N (n+1) 2 (-1) := by
  have h := balance n 2 (by omega : n+1+2<N) (-1)
  push_cast at h
  rw [show (2:ZMod N)+1=3 by ring,
    show (1:ZMod N)-2= -1 by ring,neg_neg,odd_turn _ (-1) 1,
    show (1:ZMod N)-(-1)-1=1 by ring] at h
  unfold A B
  linear_combination -h

theorem slant (hn : n+2<N) :
    ((n:ℂ)+1)*(B N n 2 1-B N n 2 0) = 9*A N (n+1) 2 (-1) := by
  have h := balance n 1 (by omega : n+1+1<N) 1
  push_cast at h
  rw [mul_one,sub_self,one_add_one_eq_two,odd_turn _ 0 (-1),
    show (1:ZMod N)-0-(-1)=2 by ring] at h
  have hh := odd_turn (symb n) (0:ZMod N) (-1)
  rw [show (1:ZMod N)-0-(-1)=2 by ring] at hh
  have hr : odd N (symb n) 2 (-1) = odd N (symb n) 2 0 := by
    rw [← hh,odd_swap,odd_turn _ (-1) 0,show (1:ZMod N)-(-1)-0=2 by ring]
  have he := even_turn (symb (n+1)) (-1:ZMod N) (-1)
  rw [even_neg,show -(-1:ZMod N)-(-1)=2 by ring] at he
  rw [hr,he] at h
  exact h.symm

end Coil

end Kondo
