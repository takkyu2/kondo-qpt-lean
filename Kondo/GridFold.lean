module

public import Kondo.GridProfile

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes

abbrev Freq (N : ℕ) := Axis → ZMod N
variable [NeZero N]

def avg (f : Freq N → ℝ) := (∑ k, f k)/(Fintype.card (Freq N):ℝ)

theorem size (N : ℕ) [NeZero N] : Fintype.card (Freq N) = N^3 := by
  simp [Freq,Axis,ZMod.card]

theorem vol (N : ℕ) [NeZero N] : (0:ℝ) < Fintype.card (Freq N) := by positivity

theorem tone_add (k : Freq N) (u v : Z) : tone k (u+v) = tone k u * tone k v := by
  simp only [tone,Pi.add_apply,Int.cast_add,mul_add,root_add,prod_mul_distrib]

def moment (N : ℕ) [NeZero N] (n : ℕ) (v : Z) :=
  avg (fun k : Freq N => profile k ^ n * (tone k v).re)

theorem moment_start (N : ℕ) [NeZero N] (v : Z) :
    moment N 0 v = if (fun i => (v i : ZMod N)) = (0 : Freq N) then 1 else 0 := by
  simp only [moment,avg,pow_zero,one_mul,← Complex.re_sum]
  split
  · next h =>
    have ht (k : Freq N) : tone k v = 1 := by
      refine prod_eq_one fun i _ => ?_
      rw [show (v i : ZMod N) = 0 from congrFun h i,mul_zero,root_zero]
    simp only [ht,sum_const,card_univ,nsmul_eq_mul,mul_one,Complex.natCast_re,div_self (vol _).ne']
  · next h =>
    have he : ∃ i, (v i : ZMod N) ≠ 0 := not_forall.mp (fun he => h (funext he))
    obtain ⟨i,hi⟩ := he
    have hz : (∑ k : Freq N, tone k v) = 0 := by
      unfold tone
      rw [← Fintype.prod_sum (fun i (j : ZMod N) => root (j*(v i:ZMod N)))]
      exact prod_eq_zero (mem_univ i) (by rw [DOS.char_sum,ite_eq_right hi])
    rw [hz,Complex.zero_re,zero_div]

theorem moment_zero (N : ℕ) [NeZero N] (n : ℕ) :
    moment N n 0 = avg (fun k : Freq N => profile k^n) := by
  simp [moment,tone]

end Grid

end Kondo
