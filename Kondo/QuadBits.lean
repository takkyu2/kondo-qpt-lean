module

public import Kondo.QuadBase
public import Kondo.DuoBits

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

theorem switches_scale (x : Bits T) (w : T → ℝ) (s : ℝ) :
    switches x (s • w) = s ^ count x * switches x w := by
  rw [switches,switches,count,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases x i <;> simp

theorem switches_one (w : T → ℝ) (i : T) : switches (singleBit i) w = w i := by
  rw [switches,prod_eq_single_of_mem i (mem_univ _)]
  · simp [singleBit,down]
  exact fun j _ h => by simp [singleBit,flip_there h,down]

theorem switches_pair (w : T → ℝ) (h : i ≠ j) : switches (twoBit i j) w = w i * w j := by
  rw [switches,← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single_of_mem j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)]
  · simp [two_entry h]
  exact fun k hk hkj => by simp [two_entry h,(mem_erase.mp hk).1,hkj]

theorem single_count (i : T) : count (singleBit i) = 1 := by
  have hh := count_flip (down T) i
  rw [down_count] at hh
  simpa [singleBit,down] using hh

theorem pair_count (h : i ≠ j) : count (twoBit i j) = 2 := by
  have hh := count_flip (singleBit j) i
  rw [single_count,show singleBit j i = false by simp [singleBit,flip_there h,down]] at hh
  simpa [twoBit] using hh

theorem one_iff (x : Bits T) : count x = 1 ↔ ∃ i, x = singleBit i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Fold.count_pos (by omega : 0 < count x)
    have he := count_zero (a := flip i x) (by have := drop hi;omega)
    exact ⟨i,by rw [singleBit,← he,flip_twice]⟩
  rintro ⟨i,rfl⟩
  exact single_count _

theorem two_iff (x : Bits T) : count x = 2 ↔ ∃ i j, i ≠ j ∧ x = twoBit i j := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Fold.count_pos (by omega : 0 < count x)
    obtain ⟨j,hj⟩ := (one_iff (flip i x)).mp (by have := drop hi;omega)
    refine ⟨i,j,?_,by rw [twoBit,← hj,flip_twice]⟩
    rintro rfl
    have := congrFun hj i
    simp [hi,singleBit,down] at this
  rintro ⟨i,j,h,rfl⟩
  exact pair_count h

end Pulse

end Kondo
