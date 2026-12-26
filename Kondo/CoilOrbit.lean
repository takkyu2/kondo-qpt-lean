module

public import Kondo.CoilShift
public import Kondo.RevCoeff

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


variable (N n : ℕ) [NeZero N]

def A (N n : ℕ) [NeZero N] := even N (symb n)
def B (N n : ℕ) [NeZero N] := odd N (symb n)

theorem anchor : A N n 0 0 = (mom N n:ℂ) := by
  simp [A,even,four,radial,symb,mom,DOS.avg]

theorem first : B N n 0 0 = (3*Reverse.delta N n : ℝ) := by
  have ht := shift_back (0:ZMod N) 0 n
  have he : odd N (symb n) 1 0 = odd N (symb n) 0 0 := by
    simpa only [sub_zero] using (odd_turn (symb n) (0:ZMod N) 0).symm
  rw [zero_add,odd_swap _ 0 1,he] at ht
  change _ = 9*(A N n 0 0 - A N (n+1) 0 0) at ht
  rw [anchor,anchor] at ht
  rw [Reverse.delta,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,B]
  linear_combination ht/3

theorem face :
    2*A N n 1 0 = B N n 0 0-A N n 0 0 := by
  have he := links (symb n) (0:ZMod N) 0
  rw [zero_sub,even_swap _ 0 (-1),← neg_zero (G := ZMod N)] at he
  simp only [neg_zero] at he
  have hh : even N (symb n) (-1) 0 = even N (symb n) 1 0 := by
    simpa only [neg_zero] using even_neg (symb n) (1:ZMod N) 0
  rw [hh] at he
  unfold A B
  linear_combination -he

theorem belt :
    B N n 1 1 + B N n 2 0 + B N n 0 0 = 9*(A N n 1 0-A N (n+1) 1 0) := by
  have he := shift_back (1:ZMod N) 0 n
  have ht := odd_turn (symb n) (0:ZMod N) 0
  simp only [sub_zero] at ht
  rw [zero_add,one_add_one_eq_two,← ht] at he
  unfold A B
  linear_combination he

theorem outer :
    A N n 2 (-1) = B N n 1 1 - 2*A N n 1 0 := by
  have ht := links (symb n) (1:ZMod N) 1
  rw [sub_self,even_swap _ 0 1] at ht
  have he := even_turn (symb n) (-1:ZMod N) (-1)
  rw [even_neg,show -(-1:ZMod N)-(-1)=2 by ring] at he
  unfold A B
  rw [← he,ht]
  ring

end Coil

end Kondo
