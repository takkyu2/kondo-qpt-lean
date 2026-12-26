module

public import Kondo.CWalkGeom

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

theorem split (hs : 0 < s) (hl : l ≤ m) :
    qSq (cubeJ m) 0 s = polyQ l s + τ (@residue m l s) := by
  induction l with
  | zero =>
    rw [DOS_eq hs]
    simp only [polyQ,range_zero,sum_empty,zero_add,τ,residue,mul_zero,pow_zero,one_div]
  | succ l ih =>
    rw [ih (by omega),average_step hs (by omega : 2*(2*l+1) < 4*m+6),polyQ,polyQ,
      sum_range_succ,add_assoc]

theorem rem_bound (hs : 0 < s) (hl : l ≤ m) :
    0 ≤ τ (@residue m l s) ∧ τ (@residue m l s) ≤ μ l / s^2 := by
  have hh (k : Cube m) : 0 ≤ residue l s k ∧ residue l s k ≤ drift k^(2*l)/s^2 := by
    have hp : s^2 ≤ s^2+6-score k := by linarith only [score_cap k]
    have hd := (sq_pos_of_pos hs).trans_le hp
    have hn : 0 ≤ drift k^(2*l) := by rw [mul_comm 2,pow_mul]; positivity
    rw [residue,mul_pow]
    have hb := baseAt_bound (by norm_num : (0:ℝ)<6) s
    refine ⟨div_nonneg (mul_nonneg hn (pow_nonneg hb.1.le _)) hd.le,?_⟩
    exact div_le_div₀ hn (mul_le_of_le_one_right hn (pow_le_one₀ hb.1.le hb.2))
      (sq_pos_of_pos hs) hp
  refine ⟨div_nonneg (sum_nonneg fun k _ => (hh k).1) (volume m).le,?_⟩
  have hi := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun k _ => (hh k).2) (volume m).le
  rw [← sum_div,div_right_comm] at hi
  exact hi.trans_eq (congrArg (· / s^2) (even_drift (by omega : 4*l < 4*m+6)))

theorem bracket (hs : 0 < s) (hl : l ≤ m) :
    polyQ l s ≤ qSq (cubeJ m) 0 s ∧ qSq (cubeJ m) 0 s ≤ polyQ l s + μ l / s^2 := by
  rw [split hs hl]
  exact ⟨le_add_of_nonneg_right (rem_bound hs hl).1,add_le_add_right (rem_bound hs hl).2 _⟩

end CWalk

end Kondo
