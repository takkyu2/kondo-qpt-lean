module

public import Kondo.CWalkDispersion
public import Kondo.CWalkWeight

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

def μ (n : ℕ) := Trinomial.back n * wall n

def polyQ (l : ℕ) (s : ℝ) := ∑ j ∈ range l, μ j * weight 6 (2*j) s

def residue (l : ℕ) (s : ℝ) (k : Cube m) :=
  (drift k * baseAt 6 s)^(2*l)/(s^2+6-score k)

theorem score_cap (k : Cube m) : score k ≤ 6 := by
  have hh := le_of_abs_le (drift_abs k)
  unfold drift at hh
  linarith

theorem geom_step (hs : 0 < s) (k : Cube m) (n : ℕ) :
    residue n s k = drift k ^ (2*n) * weight 6 (2*n) s +
      drift k ^ (2*n+1) * weight 6 (2*n+1) s + residue (n+1) s k := by
  have hp : 0 < s^2+6-score k := by linarith only [sq_pos_of_pos hs,score_cap k]
  rw [residue,residue,Nat.mul_add,mul_one,pow_add _ (2*n) 2,weight,weight,
    pow_succ (drift k) (2*n),pow_succ (baseAt 6 s) (2*n),mul_pow _ _ (2*n)]
  generalize (drift k)^(2*n) = p
  generalize (baseAt 6 s)^(2*n) = b
  unfold drift baseAt
  field_simp
  ring

theorem odd_drift (hn : 2*(2*n+1) < 4*m+6) :
    τ (fun k : Cube m => drift k ^ (2*n+1)) = 0 := by
  simp only [τ,drift,div_pow,← sum_div,odd_score hn,zero_div]

theorem average_step (hs : 0 < s) (hn : 2*(2*n+1) < 4*m+6) :
    τ (@residue m n s) = μ n * weight 6 (2*n) s + τ (@residue m (n+1) s) := by
  have h1 := even_drift (by omega : 4*n < 4*m+6)
  have h2 := odd_drift hn
  unfold τ at *
  simp only [geom_step hs _ n,sum_add_distrib,← Finset.sum_mul,add_div,
    mul_div_right_comm _ (weight _ _ _),h1,h2,zero_mul,add_zero,μ]

end CWalk

end Kondo
