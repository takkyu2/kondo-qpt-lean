module

public import Kondo.ReturnExpand
public import Kondo.ReturnModes
public import Kondo.ReturnDecay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

open DOS
open scoped ComplexConjugate

variable {L N : ℕ} [NeZero N]

theorem two (hn : n < N) :
    (∑ j : ZMod N, ‖1+root j‖^(2*n)) = N * bin (2*n) n := by
  rw [expand hn]
  simp only [norm_one,one_pow,mul_one,bin]
  congr 1
  exact_mod_cast Nat.sum_range_choose_sq n

theorem three (hn : n < N) :
    (∑ j : ZMod N × ZMod N, ‖honeyF j‖^(2*n)) = (N:ℝ)^2 * loops n := by
  simp only [Fintype.sum_prod_type,honeyF,expand hn,← Finset.mul_sum]
  rw [sum_comm,sq,mul_assoc,loops]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have ht : k < N := by rw [mem_range] at hk; omega
  rw [← Finset.mul_sum,two ht,paths]
  ring

def walk (L : ℕ) := (1/3:ℝ) • Matrix.of (honeyJ L)

theorem honey_return (hn : n < L+3) (i : Honey L) :
    (walk L ^ (2*n)) i i = back n := by
  have ht := mode_sum (DOS.honey_modes i) n
  rw [three hn,Fintype.card_prod,ZMod.card,Nat.cast_mul,mul_comm _ (loops n),
    sq ((L+3:ℕ):ℝ)] at ht
  have hy := mul_right_cancel₀ (by positivity : ((L+3:ℕ):ℝ)*((L+3:ℕ):ℝ) ≠ 0) ht
  rw [walk,smul_pow,Matrix.smul_apply,smul_eq_mul,hy,back,pow_mul,
    show (1/3:ℝ)^2=1/9 by norm_num,div_pow,one_pow,div_mul_eq_mul_div,one_mul]

end Trinomial

end Kondo
