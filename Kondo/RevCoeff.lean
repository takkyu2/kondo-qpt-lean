module

public import Kondo.RevCheck
public import Kondo.RevConvolve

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

def delta (N : ℕ) [NeZero N] (n : ℕ) := mom N n - mom N (n+1)

theorem delta_nn (N : ℕ) [NeZero N] (n : ℕ) : 0 ≤ delta N n := by
  apply sub_nonneg.mpr
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (rev_bounds _).1 _) (rev_bounds _).2

theorem edge_formula (hn : n < 160) (hv : 160 < N) :
    delta N n = edgeDigit n/((9:ℝ)^n*9) := by
  have he : delta N n = (9*(digit n:ℝ)-digit (n+1))/(9^n*9) := by
    rw [delta,exact_moment check_160 (by omega : n ≤ 160+1) (by omega),
      exact_moment check_160 (by omega : n+1 ≤ 160+1) (by omega),pow_succ]
    field_simp
  have hx := delta_nn N n
  rw [he,le_div_iff₀ (by positivity),zero_mul,sub_nonneg] at hx
  rw [he,edgeDigit,Nat.cast_sub (by exact_mod_cast hx),Nat.cast_mul,Nat.cast_ofNat]

theorem conv_formula (a : ℕ → ℕ) (b : ℕ → ℝ) (S : ℝ)
    (h : ∀ i ≤ n, b i = a i / ((9:ℝ)^i*S)) :
    conv b n = pairSum a n / ((9:ℝ)^n*S^2) := by
  rw [conv,pairSum,addUp_sum,Nat.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [h _ hh,h _ (Nat.sub_le _ _),div_mul_div_comm,Nat.cast_mul,
    mul_mul_mul_comm ((9:ℝ)^i),← pow_add,Nat.add_sub_of_le hh,sq]

end Reverse

end Kondo
