module

public import Kondo.GapAvg
public import Kondo.HoneyMode
public import Kondo.LogTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

open Real

theorem honey_pole (hs : 0 < s) (hv : 4000 ≤ N*s) (hs' : s ≤ 1) :
    avg (fun k : ZMod N × ZMod N => (s^2+‖honeyF k‖^2)⁻¹) ≤
      0.742 + 0.381*log s⁻¹ := by
  have hz (i : ZMod N) : ‖1+root i‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [root_norm,norm_one]; norm_num)
  have hh := sum_le_sum (s := univ) (fun i _ => one_angle hs hv (hz i))
  rw [avg,Fintype.sum_prod_type,div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  simp only [div_eq_mul_one_div (N * ((1001:ℝ)/1000)),← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (avg_pole hs hv hs') (by positivity : 0 ≤ N *
    ((1001:ℝ)/1000))).trans ?_
  rw [Fintype.card_prod,ZMod.card,Nat.cast_mul]
  have ht := log_nonneg ((one_le_inv₀ hs).mpr hs')
  linarith only [mul_nonneg (sq_nonneg (N:ℝ)) ht,sq_nonneg (N:ℝ)]

theorem honey_q (L : ℕ) (hs : 0 < s) (hv : 4000 ≤ ((L:ℝ)+3)*s) (hs' : s ≤ 1)
    (x : Honey L) : qSq (honeyJ L) x s ≤ 0.742 + 0.381*log s⁻¹ := by
  rw [(honey_modes x).q honey_symm hs]
  exact honey_pole hs (by push_cast; exact hv) hs'

end DOS

end Kondo
