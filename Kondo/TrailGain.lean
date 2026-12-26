module

public import Kondo.TrailCloud

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

theorem gain_exp {b : ℝ} (h : b ≤ ((n:ℝ)+1)/4) :
    Real.exp b ≤ (4/3:ℝ) * 2^n := by
  have he : Real.exp (1/4) ≤ 4/3 := by
    have hh := Real.add_one_le_exp (-(1/4))
    rw [Real.exp_neg] at hh
    have h' := Real.exp_pos (1/4)
    field_simp at hh
    linarith
  apply (Real.exp_le_exp.mpr h).trans
  rw [show ((n:ℝ)+1)/4 = 1/4 + n*(1/4) by ring,Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul he (pow_le_pow_left₀ (Real.exp_pos _).le (he.trans (by norm_num)) _)
    (by positivity) (by norm_num)

theorem gain_step {b k p q : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {m : ℕ} (h : b ≤ ((n:ℝ)+m+1)/4) :
    k/4 * p * q * Real.exp b ≤ k * (1/3 * (2^n * p) * (2^m * q)) := by
  have he := gain_exp (n := n+m) (b := b) (by push_cast; exact h)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

omit [Fintype V] in
theorem strength_abs (f : V → ℝ) (l : Label V) :
    |((1/4:ℝ) • strengths f) l| = |f l.1| / 4 := by
  have hs (b : Bool) : |Fold.sig b| = 1 := by cases b <;> norm_num [Fold.sig]
  simp only [Pi.smul_apply,smul_eq_mul,strengths,legSign,abs_mul,hs,one_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  ring

end Growth

end Kondo
