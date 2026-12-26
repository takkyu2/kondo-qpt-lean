module

public import Kondo.CoilSym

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


theorem chi_pred (i j : ZMod N) (k : Grid N) : chi (i-1) j k = chi i j k * root k.1 := by
  rw [sub_eq_add_neg,← add_zero j,chi_add,add_zero]
  simp [chi,Bloch.phase]

theorem chi_pred' (i j : ZMod N) (k : Grid N) : chi i (j-1) k = chi i j k * root k.2 := by
  rw [sub_eq_add_neg,← add_zero i,chi_add,add_zero]
  simp [chi,Bloch.phase]

theorem chi_succ (i j : ZMod N) (k : Grid N) : chi (i+1) j k = chi i j k * conj (root k.1) := by
  rw [← add_zero j,chi_add,add_zero]
  simp [chi,Bloch.phase]

theorem chi_succ' (i j : ZMod N) (k : Grid N) : chi i (j+1) k = chi i j k * conj (root k.2) := by
  rw [← add_zero i,chi_add,add_zero]
  simp [chi,Bloch.phase]

variable (f : ℝ → ℝ) (i j : ZMod N)

theorem links : odd N f i j = even N f i j + even N f (i-1) j + even N f i (j-1) := by
  simp only [odd,even,four,← add_div,← sum_add_distrib,chi_pred,chi_pred',honeyF]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem backwards : odd N f (-i) (-j) =
    four (fun k => conj (honeyF k) * radial N f k) i j := by
  rw [← real_odd]
  simp only [odd,four,map_div₀,map_sum,map_mul,map_natCast]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp [radial,chi,Bloch.phase]

def symb (n : ℕ) (x : ℝ) := x^n

theorem shift_back (n : ℕ) :
    odd N (symb n) i j + odd N (symb n) (i+1) j + odd N (symb n) i (j+1) =
    9*(even N (symb n) i j - even N (symb (n+1)) i j) := by
  simp only [odd,even,four,← add_div,← sub_div,← mul_div_assoc,← sum_add_distrib,
    ← sum_sub_distrib,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have he : 9*(1-(rev k:ℂ)) = honeyF k * conj (honeyF k) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,rev,band]
    push_cast
    ring
  simp only [chi_succ,chi_succ',radial,symb,Complex.ofReal_pow,Complex.ofReal_mul,pow_succ]
  simp only [honeyF,map_add,map_one] at he ⊢
  linear_combination -chi i j k*(rev k:ℂ)^n * he

end Coil

end Kondo
