module

public import Kondo.TrailHit
public import Kondo.TrailMass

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

def touch (J : V → V → ℝ) (a : ℝ) (j i : V) (d : Run V) :=
  if j ∈ extent i d then boost J a i d else 0

theorem touch_nn (ha : 0 ≤ a) (J : V → V → ℝ) (j i : V) (d : Run V) :
    0 ≤ touch J a j i d := by
  rw [touch]
  split
  · exact boost_nn ha _ _ _
  · exact le_rfl

theorem touch_sum (m : Mild o J g u a) (j : V) :
    (∑ i, ∑ d, touch J a j i d) ≤ 15/11 := by
  simp only [Fintype.sum_option,Fintype.sum_sigma,sum_add_distrib]
  refine le_trans ?_ ((geo_end (by norm_num : (0:ℝ) ≤ 4/15) (by norm_num) (level V)).trans
    (by norm_num : (1-4/15:ℝ)⁻¹ ≤ 15/11))
  apply add_le_add
  · simp only [touch,extent,mem_univ,↓reduceIte,boost,amount,depth,sum_const,card_univ,
      nsmul_eq_mul]
    have hh : (Fintype.card V : ℝ) ≤ (4:ℝ)^level V := by
      exact_mod_cast le_trans (show Fintype.card V ≤ 2*level V+1 by unfold level; omega)
        (power_size (level V))
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
    rw [← mul_pow,← mul_pow]
    norm_num
  · rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    exact hit_level m j k.val

end Growth

end Kondo
