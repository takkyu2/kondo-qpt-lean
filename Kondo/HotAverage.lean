module

public import Kondo.HotRemove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

theorem average {D : Type} [Fintype D] [Nonempty D] {p q z : ℝ} {f : D → ℝ}
    (ha : |∑ k, f k| ≤ p * Fintype.card D) (hb : ∀ k, |f k - z| ≤ q) :
    |z| ≤ p+q := by
  have h := (abs_sum_le_sum_abs (fun k => f k-z) univ).trans
    (sum_le_sum (fun k _ => hb k))
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
  have hn : 0 < (Fintype.card D : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn, mul_add,mul_comm _ p]
  have he := abs_sub_abs_le_abs_sub ((Fintype.card D:ℝ)*z) (∑ k, f k)
  rw [abs_sub_comm] at he
  linarith only [he,h,ha]

omit [Fintype V] in
theorem induced {a d : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hi : i ∈ S) :
    d*2^(S.erase i).card*a + (2*d*2^S.card*a+h*a)/7 ≤
      (d*(4/5)+h/5)*2^S.card*a := by
  have hn : (S.erase i).card + 1 = S.card := card_erase_add_one hi
  have hv : (1:ℝ) ≤ 2^(S.erase i).card := one_le_pow₀ (by norm_num)
  have hb : 0 ≤ d*2^(S.erase i).card*a := by positivity
  rw [← hn,pow_succ]
  linarith only [hb, mul_le_mul_of_nonneg_right hv (mul_nonneg hh ha),mul_nonneg hh ha]

end Hot

end Kondo
