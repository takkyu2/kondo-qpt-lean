module

public import Kondo.CoilChar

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


def radial (N : ℕ) [NeZero N] (f : ℝ → ℝ) (k : Grid N) : ℂ := f (rev k)
def even (N : ℕ) [NeZero N] (f : ℝ → ℝ) := four (radial N f)
def odd (N : ℕ) [NeZero N] (f : ℝ → ℝ) :=
  four (fun k => honeyF k * radial N f k)

variable (f : ℝ → ℝ) (i j : ZMod N)

theorem rev_swap (k : Grid N) : rev k.swap = rev k := by
  simp [rev,band,honeyF,add_right_comm]

theorem rev_neg (k : Grid N) : rev (-k) = rev k := by
  have hh : honeyF (-k) = conj (honeyF k) := by simp [honeyF]
  rw [rev,rev,band,band,hh,Complex.norm_conj]

theorem even_swap : even N f i j = even N f j i :=
  four_swap (fun k => by simp [radial,rev_swap]) _ _

theorem odd_swap : odd N f i j = odd N f j i :=
  four_swap (fun k => by simp [radial,rev_swap,honeyF,add_right_comm]) _ _

theorem even_turn : even N f i j = even N f (-i-j) j := by
  unfold even four
  rw [← Equiv.sum_comp (Radial.turn N) (fun k => chi i j k * radial N f k)]
  simp only [chi_turn,radial,rev_turn]

theorem odd_turn : odd N f i j = odd N f (1-i-j) j := by
  unfold odd four
  rw [← Equiv.sum_comp (Radial.turn N) (fun k => chi i j k * (honeyF k * radial N f k))]
  refine congrArg (fun z : ℂ => z/_) (sum_congr rfl fun k _ => ?_)
  have hh : chi 1 (0 : ZMod N) k = conj (root k.1) := by simp [chi_x]
  rw [chi_turn,F_turn,show 1-i-j= -i-j+1 by ring]
  have ht := chi_add (-i-j) j 1 0 k
  rw [add_zero,hh] at ht
  simp only [radial,rev_turn,ht]
  ring

theorem even_neg : even N f (-i) (-j) = even N f i j := by
  unfold even four
  rw [← Equiv.sum_comp (Equiv.neg (Grid N)) (fun k => chi (-i) (-j) k * radial N f k)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  change chi (-i) (-j) (-k) * radial N f (-k) = _
  simp only [chi,radial,rev_neg,Bloch.phase,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]

theorem real_even : conj (even N f i j) = even N f i j := by
  conv_rhs => rw [← even_neg f i j]
  simp [even,four,radial,chi,Bloch.phase]

theorem real_odd : conj (odd N f i j) = odd N f i j := by
  unfold odd four
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (Grid N)) (fun k => chi i j k * (honeyF k * radial N f k))]
  simp [chi,Bloch.phase,radial,rev_neg,honeyF]

end Coil

end Kondo
