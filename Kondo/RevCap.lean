module

public import Kondo.RevBound
public import Kondo.RevSquareInt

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

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

theorem w_cap (i : ℕ) (s : ℝ) : w i s ≤ 1/9 :=
  (w_bound _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))

theorem series_cap {b : ℕ → ℝ} {v : ℕ → ℝ → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1)
    (hv : ∀ i s, v i s ≤ 1/9) (s : ℝ) : series b v 160 s ≤ 2900 := by
  have hh (i : ℕ) (hi : i ∈ range 160) : conv b i * v i s ≤ 160*(1/9) := by
    have ht (k : ℕ) (_ : k ∈ range (i+1)) : b k * b (i-k) ≤ 1 :=
      (mul_le_of_le_one_right (hb _) (hu _)).trans (hu _)
    have hl := sum_le_sum ht
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at hl
    have hq : (↑(i+1) : ℝ) ≤ 160 := by
      rw [Finset.mem_range] at hi
      exact_mod_cast (by omega : i+1 ≤ 160)
    exact mul_le_mul_of_nonneg_left (hv i s)
      (show 0 ≤ conv b i from sum_nonneg fun _ _ => mul_nonneg (hb _) (hb _)) |>.trans
        (mul_le_mul_of_nonneg_right (hl.trans hq) (by norm_num))
  exact (sum_le_sum hh).trans (by norm_num)

theorem even_cap (N : ℕ) [NeZero N] (s : ℝ) :
    series (mom N) raise 160 s ≤ 2900 :=
  series_cap (mom_nn N) (mom_le_one N) (fun i t =>
    (sub_le_self _ (w_pos (i+1) t).le).trans (w_cap i t)) s

theorem odd_cap (N : ℕ) [NeZero N] (s : ℝ) :
    series (delta N) shift 160 s ≤ 2900 :=
  series_cap (delta_nn N) (fun i => (sub_le_self _ (mom_nn N (i+1))).trans (mom_le_one N i))
    (fun i t => w_cap (i+1) t) s

end Reverse

end Kondo
