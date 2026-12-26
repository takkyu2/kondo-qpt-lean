module

public import Kondo.RevEnds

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

def band (k : ZMod N × ZMod N) := ‖honeyF k‖^2 / 9
def rev (k : ZMod N × ZMod N) := 1 - band k

theorem band_bounds (k : ZMod N × ZMod N) : 0 ≤ band k ∧ band k ≤ 1 := by
  have hh := norm_add_le (1 + root k.1) (root k.2)
  have hl := norm_add_le (1:ℂ) (root k.1)
  rw [root_norm] at hh
  rw [root_norm,norm_one] at hl
  have ht : ‖honeyF k‖ ≤ 3 := by unfold honeyF; linarith
  unfold band
  exact ⟨by positivity, by nlinarith [norm_nonneg (honeyF k)]⟩

theorem rev_bounds (k : ZMod N × ZMod N) : 0 ≤ rev k ∧ rev k ≤ 1 :=
  ⟨sub_nonneg.mpr (band_bounds k).2,sub_le_self _ (band_bounds k).1⟩

theorem band_sum (hn : n < N) :
    (∑ k : ZMod N × ZMod N, band k^n) = (N:ℝ)^2 * Trinomial.back n := by
  simp only [band,div_pow,← pow_mul,← Finset.sum_div,three hn,Trinomial.back,mul_div_assoc]

theorem node_left (hn : n+1 < N) :
    (∑ k : ZMod N × ZMod N, node n 0 (band k)) = 0 := by
  cases n with
  | zero =>
    have he (x : ℝ) : node 0 0 x = 9*x^1-3*x^0 := by simp [node,jet,one,two]
    simp only [he,sum_sub_distrib,← Finset.mul_sum,band_sum hn,
      band_sum (by omega : 0 < N),Trinomial.first.1]
    have hb : Trinomial.back 0 = 1 := by norm_num [Trinomial.back,loops,paths,bin]
    rw [hb]
    ring
  | succ n =>
    simp only [front,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,band_sum hn,
      band_sum (by omega : n+1 < N),band_sum (by omega : n < N)]
    linear_combination (N:ℝ)^2 * back_rec n

theorem node_sum (hn : i+j+1 < N) :
    (∑ k : ZMod N × ZMod N, node i j (band k)) = 0 := by
  induction j generalizing i with
  | zero => exact node_left hn
  | succ j ih =>
    simp only [node_step,sum_sub_distrib,ih (by omega : i+j+1 < N),
      ih (by omega : i+1+j+1 < N),sub_zero]

end Reverse

end Kondo
