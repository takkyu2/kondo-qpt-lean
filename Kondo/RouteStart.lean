module

public import Kondo.RouteBin
public import Kondo.RouteMoment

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

theorem origin_even (i : ℕ) : W 0 (2*i) 0 = CWalk.closed i := by
  rw [← zero_moment 0 (le_refl (2*i)),τ]
  simp only [add_zero,even_score (by omega : 4*i < 4*(2*i)+6),
    mul_div_cancel_left₀ _ (volume (2*i)).ne',closed_cast]

theorem origin_odd (i : ℕ) : W 0 (2*i+1) 0 = 0 := by
  rw [← zero_moment 0 (le_refl (2*i+1)),τ]
  simp only [add_zero,odd_score (by omega : 2*(2*i+1) < 4*(2*i+1)+6),zero_div]

theorem origin (n : ℕ) : W 0 n 0 = base n := by
  rcases Nat.even_or_odd n with ⟨i,hi⟩|⟨i,hi⟩
  · rw [hi,← two_mul,origin_even,base_even]
  rw [hi,origin_odd,base_odd,Nat.cast_zero]

theorem origin_lazy (n : ℕ) : W 1 n 0 = lazyBase n := by
  rw [← zero_moment 1 (le_refl n),τ,lazyBase,Reverse.addUp_sum,Nat.cast_sum]
  simp only [add_pow,one_pow,mul_one]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he := zero_moment 0 (show i ≤ n by rw [mem_range] at hi; omega)
  simp only [τ,add_zero,origin] at he
  rw [← Finset.sum_mul,mul_div_right_comm,he,Nat.cast_mul,comb_eq,mul_comm]

end Routes

end Kondo
