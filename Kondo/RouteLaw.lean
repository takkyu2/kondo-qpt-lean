module

public import Kondo.CWalkBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open Kondo.Cubic CWalk

def removed (m : ℕ) (d : ℝ) (x : Cube m) :=
  kernel m d x - if x = 0 then kernel m d 0 else 0

def P (m : ℕ) (d : ℝ) (x : Cube m) := removed m d x / off m d
def p (d : ℝ) (k : Cube m) := hat (P m d) k

theorem sum_removed (m : ℕ) (d : ℝ) : Cubic.total (removed m d) = off m d := by
  simp only [Cubic.total,removed,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,off]

theorem off_pos (h : Size m d) : 0 < off m d := by linarith only [h.off.1]

theorem P_ok (h : Size m d) : Prob (P m d) := by
  have hs : Sym (removed m d) := by
    intro x
    simp only [removed,kernel_sym _ h.pos x,neg_eq_zero]
  have hn (i : Cube m) : 0 ≤ removed m d i := by
    by_cases hi : i=0
    · simp [removed,hi]
    simpa [removed,hi] using kernel_nonneg m h.pos i
  have he := prob_of_row hs hn ((sum_removed m d).symm ▸ off_pos h : 0 < Cubic.total (removed m d))
  rw [sum_removed] at he
  exact he

theorem P_zero (m : ℕ) (d : ℝ) : P m d 0 = 0 := by simp [P,removed]

theorem p_energy (h : Size m d) (k : Cube m) :
    energy (kernel m d) k = off m d * (1-p d k) := by
  have he : energy (kernel m d) k = energy (removed m d) k := by
    rw [energy_form,energy_form]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i=0 <;> simp [removed,hi,co]
  rw [he,energy,show ∑ i, removed m d i = off m d from sum_removed m d,p,hat,hat]
  simp only [P,div_mul_eq_mul_div,← Finset.sum_div]
  field_simp [(off_pos h).ne']

end Routes

end Kondo
