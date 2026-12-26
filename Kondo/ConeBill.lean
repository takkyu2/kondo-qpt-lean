module

public import Kondo.ConeWalk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

def toll (J : V → V → ℝ) (i j : V) (p : ℕ × ℕ) : ℝ :=
  (if p = (0,0) then 1 else 2) * ((1/39:ℝ)^(p.1+p.2) * ((reach J ^ (p.1+p.2)) i j : ℝ))

def fare (J : V → V → ℝ) (i j : V) : ℝ := ∑' p, toll J i j p

theorem toll_nn (i j : V) (p : ℕ × ℕ) : 0 ≤ toll J i j p := by
  unfold toll
  split <;> positivity

theorem fare_nn (i j : V) : 0 ≤ fare J i j := tsum_nonneg (toll_nn i j)

theorem fare_sym (hj : ∀ i j, J i j = J j i) (i j : V) : fare J i j = fare J j i := by
  refine tsum_congr fun p => ?_
  rw [toll,toll,reach_sym hj _ i j]

def fee (p : ℕ × ℕ) := 2 * (7/39:ℝ)^(p.1+p.2) - if p = (0,0) then 1 else 0

theorem fee_sum : HasSum fee (2*(1-(7/39:ℝ))⁻¹*(1-(7/39:ℝ))⁻¹-1) := by
  have hm := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (7/39:ℝ)) (by norm_num)
  have hh := hm.mul hm (hm.summable.mul_of_nonneg hm.summable
    (fun n => by simp;positivity) (fun n => by simp;positivity))
  have he := (hh.mul_left 2).sub (hasSum_ite_eq (0,0) (1:ℝ))
  unfold fee
  simpa only [pow_add,mul_assoc] using he

variable (hr : ∀ i, ∑ j, (reach J i j : ℝ) ≤ 7)

include hr in
theorem toll_row (i : V) (p : ℕ × ℕ) : ∑ j, toll J i j p ≤ fee p := by
  by_cases h : p = (0,0)
  · subst p
    simp [toll,fee,Matrix.one_apply]
    norm_num
  simp only [toll,fee,h,↓reduceIte,← Finset.mul_sum,sub_zero]
  rw [show (7/39:ℝ) = 1/39*7 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (reach_rows (by norm_num) hr _ i) (by positivity))
    (by norm_num)

include hr in
theorem toll_sum (i j : V) : Summable (toll J i j) :=
  .of_nonneg_of_le (toll_nn _ _) (fun p => (single_le_sum
    (f := fun k => toll J i k p) (fun k _ => toll_nn i k p) (mem_univ j)).trans
      (toll_row hr i p)) fee_sum.summable

include hr in
theorem fare_row (i : V) : ∑ j, fare J i j ≤ 2 := by
  unfold fare
  rw [← Summable.tsum_finsetSum (fun j _ => toll_sum hr i j)]
  have hs := summable_sum (s := univ) (fun j _ => toll_sum hr i j)
  apply (hs.tsum_le_tsum (toll_row hr i) fee_sum.summable).trans
  rw [fee_sum.tsum_eq]
  norm_num

end Pulse

end Kondo
