module

public import Kondo.GridEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

variable [NeZero N]

theorem three_abs {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b*c| ≤ 1 := by
  rw [abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

theorem mean_abs (f : Point → ℝ) (h : ∀ p, |f p| ≤ x) :
    |(∑ e ∈ table, val e * f e.1)/59105652| ≤ x := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<59105652),div_le_iff₀ (by norm_num),mul_comm,← sum0,
    Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul,abs_of_nonneg (val_pos _)]
  exact mul_le_mul_of_nonneg_left (h _) (val_pos _)

theorem profile_one (k : Freq N) : |profile k| ≤ 1 :=
  mean_abs (shape k) (fun _ => three_abs (cosN_abs _ _) (cosN_abs _ _) (cosN_abs _ _))

theorem scaled_one (i j l : ℕ) : |scaled i j l| ≤ 1 := by
  rw [scaled_eq]
  exact mean_abs (approx3 i j l) (fun _ =>
    three_abs (rounded_abs _) (rounded_abs _) (rounded_abs _))

theorem uniform (i j l : ℕ) : |scaled i j l - profile (point i j l)| ≤ 3/10^7 := by
  have he := mean_abs (fun p => approx3 i j l p - shape (point i j l) p) (estimate3 i j l)
  simp only [mul_sub,sum_sub_distrib,sub_div] at he
  rw [scaled_eq]
  exact he

theorem uniform_pow (i j l n : ℕ) :
    |scaled i j l ^ n - profile (point i j l) ^ n| ≤ n * (3/10^7:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have he := scaled_one i j l
    exact diff (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) he)
      (profile_one _) ih (uniform _ _ _)

end Grid

end Kondo
