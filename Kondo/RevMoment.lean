module

public import Kondo.RevGrid
public import Kondo.RevBarrier

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

def mom (N : ℕ) [NeZero N] (n : ℕ) :=
  avg (fun k : ZMod N × ZMod N => rev k^n)

theorem mom_nn (N : ℕ) [NeZero N] (n : ℕ) : 0 ≤ mom N n :=
  div_nonneg (sum_nonneg fun k _ => pow_nonneg (rev_bounds k).1 _) (by positivity)

theorem mom_zero (N : ℕ) [NeZero N] : mom N 0 = 1 := by
  simp [mom,avg,NeZero.ne N]

theorem mom_one (hn : 1 < N) : mom N 1 = 2/3 := by
  have he := band_sum hn
  rw [Trinomial.first.1] at he
  simp only [mom,avg,pow_one,rev,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,ZMod.card,Nat.cast_mul,mul_one] at he ⊢
  rw [he]
  field_simp
  ring

theorem mom_rec (hn : n+2 < N) :
    relation (n+1) (mom N n) (mom N (n+1)) (mom N (n+2)) := by
  have he := node_sum (by omega : 0+(n+1)+1 < N)
  simp only [rear,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at he
  unfold relation mom avg rev
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← sub_div,← add_div]
  apply div_eq_zero_iff.mpr
  left
  linear_combination -he

end Reverse

end Kondo
