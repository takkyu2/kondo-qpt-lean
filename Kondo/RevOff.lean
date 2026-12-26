module

public import Kondo.RevValues
public import Kondo.RevCap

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

def oddMass (N : ℕ) [NeZero N] (m : ℕ) := ∑ n ∈ range m, conv (delta N) n

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem eval_total :
    978 * 9^160 * 81 ≤ weighted (pairSum edgeDigit) 9 160 * 1000 := by decide +kernel

theorem odd_mass_min (hv : 160 < N) : 0.978 ≤ oddMass N 160 := by
  have hh := weighted_sum (pairSum edgeDigit) (by norm_num : 0 < 9) 160
  simp only [Nat.cast_ofNat] at hh
  have he : oddMass N 160 = weighted (pairSum edgeDigit) 9 160 / (9:ℝ)^160 / 81 := by
    rw [hh,oddMass,Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have ht := conv_formula (n := i) edgeDigit (delta N) 9 (fun j hj =>
      edge_formula (by omega) hv)
    rw [ht,div_div]
    norm_num
  have hc : (978:ℝ)*9^160*81 ≤ (weighted (pairSum edgeDigit) 9 160:ℝ)*1000 :=
    by exact_mod_cast eval_total
  rw [he,div_div,le_div_iff₀ (by positivity)]
  generalize weighted (pairSum edgeDigit) 9 160 = a at *
  linarith only [hc]

theorem odd_mass_max (N : ℕ) [NeZero N] (m : ℕ) : oddMass N m ≤ 1 := by
  apply (bounds (delta N) (delta_nn N) m).1.trans
  have he : (∑ i ∈ range m, delta N i) = 1-mom N m := by
    unfold delta
    have hh := sum_range_sub (mom N) m
    rw [sum_sub_distrib,mom_zero] at hh
    rw [sum_sub_distrib]
    linarith only [hh]
  rw [he]
  nlinarith [mom_le_one N m,mom_nn N m]

theorem wall_anti : Antitone wall := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hh : 0 ≤ wall n/(n+1:ℝ) := div_nonneg (wall_pos _).le (by positivity)
  linarith only [hh,wall_step n]

theorem odd_max (hn : 160 ≤ n) (hv : 160 < N) : oddSum N n ≤ 0.23503 := by
  have hh : oddSum N n - 0.04457 * oddMass N n ≤
      oddSum N 160 - 0.04457 * oddMass N 160 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hc : 0 ≤ conv (delta N) n :=
        sum_nonneg fun _ _ => mul_nonneg (delta_nn _ _) (delta_nn _ _)
      have ht := mul_le_mul_of_nonneg_left ((wall_anti (by omega : 160 ≤ n+1)).trans wall_cap) hc
      rw [show oddSum N (n+1) = oddSum N n + conv (delta N) n * wall (n+1) from
        sum_range_succ _ _,show oddMass N (n+1) = oddMass N n + conv (delta N) n from
        sum_range_succ _ _]
      linarith only [ht,ih]
  linarith only [hh,(odd_val hv).2,odd_mass_min hv,odd_mass_max N n]

end Reverse

end Kondo
