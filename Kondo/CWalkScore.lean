module

public import Kondo.CWalkNorm
public import Kondo.CWalkScalar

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

def score (k : Cube m) := 2*(wave k).re
def drift (k : Cube m) := score k/6

theorem move_score (u : Period m) (k : Cube m) :
    score (k+(fun _ => u)) = 2*(root u^2 * wave k).re := by
  have he : wave (k+(fun _ => u)) = root u^2 * wave k := by
    simp only [wave,Pi.add_apply,root_add,mul_pow]
    ring
  rw [score,he]

theorem rotate_all (m n : ℕ) :
    ((4*m+6:ℕ):ℝ) * (∑ k : Cube m, score k ^ n) =
      ∑ k : Cube m, ∑ u : Period m, (2*(root u^2 * wave k).re) ^ n := by
  simp only [← move_score]
  rw [sum_comm]
  have hh (u : Period m) :
      ∑ k : Cube m, score (k+fun _ => u)^n = ∑ k : Cube m, score k^n :=
    Equiv.sum_comp (Equiv.addRight (fun _ => u : Cube m)) (fun k => score k^n)
  simp only [hh,sum_const,card_univ,Period,ZMod.card,nsmul_eq_mul]

theorem even_score (hn : 4*n < 4*m+6) :
    (∑ k : Cube m, score k^(2*n)) =
      Fintype.card (Cube m) * (Trinomial.loops n * cb n : ℝ) := by
  have he := rotate_all m (2*n)
  simp only [scalar_even _ (by omega : 2*(2*n) < 4*m+6),
    ← Finset.sum_mul,← Finset.mul_sum,integral (by omega : 2*n < 4*m+6)] at he
  apply mul_left_cancel₀ (show ((4*m+6:ℕ):ℝ) ≠ 0 by positivity)
  rw [he]
  ring

theorem odd_score (hn : 2*(2*n+1) < 4*m+6) : (∑ k : Cube m, score k^(2*n+1)) = 0 := by
  have he := rotate_all m (2*n+1)
  simp only [scalar_odd _ hn,sum_const_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem even_drift (hn : 4*n < 4*m+6) :
    τ (fun k : Cube m => drift k ^ (2*n)) = Trinomial.back n * wall n := by
  simp only [τ,drift,div_pow,← sum_div,even_score hn,Trinomial.back,wall_formula]
  rw [pow_mul,show (6:ℝ)^2=9*4 by norm_num,mul_pow]
  field_simp [(volume m).ne']

end CWalk

end Kondo
