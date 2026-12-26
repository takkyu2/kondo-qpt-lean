module

public import Kondo.HotKMS
public import Kondo.HotBias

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

open Slab Pulse

theorem simplify_rise (n : ℕ) (ht : 512 ≤ T) :
    (1/T)^n / n.factorial * (2^n * rise 14 1 n) ≤ (1/8:ℝ)^n := by
  have hT : 0 < T := by linarith
  have he : 1/T*(2*(2*14)) ≤ 1/8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hT]
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he n)
  rw [rise,Nat.one_ascFactorial,mul_pow (1/T),mul_pow 2 (2*14:ℝ)]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  exact le_of_eq (by field_simp)

theorem difference (ha : LocalCost o A 13) (he : ∀ i, η i * η i = 1)
    (ho : Function.Injective o) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hi : Confined o {i} X) (hc : Cap X 1) (ht : 512 ≤ T) (n : ℕ) :
    Cap (ray (A+bias η h) X (1/T) n - ray A X (1/T) n) (h * (1/8)^n) := by
  have hb := cost_bias ho he hh
  have hl := nested_diff (ha.mono (by norm_num : (13:ℝ) ≤ 14))
    ((ha.add hb).mono (by linarith : 13+h ≤ 14))
    (hb.mono (by linarith : h ≤ 14*h)) hh hi hc (s := 1) (by simp) n
  rw [ray,ray,← smul_sub]
  have hT : 0 < T := by linarith
  refine (hl.scale _).mono (le_trans ?_ (mul_le_mul_of_nonneg_left (simplify_rise n ht) hh))
  have hn : (n:ℝ) ≤ 2^n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hr := rise_nn (by norm_num : (0:ℝ) ≤ 14) 1 n
  rw [abs_of_nonneg (by positivity : 0 ≤ (1/T)^n / n.factorial),mul_one,
    mul_comm (n:ℝ) h,mul_assoc h, mul_left_comm _ h]
  gcongr

end Hot

end Kondo
