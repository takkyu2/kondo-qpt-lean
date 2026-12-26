module

public import Kondo.QuadPairs
public import Kondo.QuadCore

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] {o : T → ℕ}
    {A : Matrix I I ℝ} {C : T → Matrix I I ℝ} {t : ℝ} {i j : T}

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem singles (w : T → ℝ) (M : Bits T → E) :
    coeffSum w M 1 = ∑ i, w i • M (singleBit i) := by
  have h (x : Bits T) :
      (if count x = 1 then switches x w else 0) • M x =
        ∑ i, if x = singleBit i then w i • M (singleBit i) else 0 := by
    rw [show (if count x = 1 then switches x w else 0) =
        (∑ i, if x = singleBit i then (1:ℝ) else 0) * switches x w by
      rw [single_card];split <;> simp]
    rw [Finset.sum_mul,Finset.sum_smul]
    exact sum_congr rfl fun i _ => by
      by_cases hx : x = singleBit i
      · simp [hx,switches_one]
      simp [hx]
  rw [coeffSum]
  simp_rw [h]
  rw [sum_comm]
  simp

theorem doubles (w : T → ℝ) (M : Bits T → E) :
    coeffSum w M 2 = (1/2:ℝ) • ∑ i, ∑ j, if i ≠ j then
      (w i*w j) • M (twoBit i j) else 0 := by
  have h (x : Bits T) :
      (if count x = 2 then switches x w else 0) • M x =
        (1/2:ℝ) • ∑ i, ∑ j, if i ≠ j ∧ x = twoBit i j then
          (w i*w j) • M (twoBit i j) else 0 := by
    rw [show (if count x = 2 then switches x w else 0) =
        (1/2:ℝ) * ((∑ i, ∑ j, if i ≠ j ∧ x = twoBit i j then (1:ℝ) else 0) * switches x w) by
      rw [pair_card];split <;> ring]
    rw [mul_smul]
    congr 1
    simp only [Finset.sum_mul,Finset.sum_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      split
      · rename_i hh
        rw [hh.2,switches_pair w hh.1,one_mul]
      rw [zero_mul,zero_smul]
  rw [coeffSum]
  simp_rw [h]
  rw [← Finset.smul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases ha : i = j <;> simp [ha]

end Pulse

end Kondo
