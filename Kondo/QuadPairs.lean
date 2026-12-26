module

public import Kondo.QuadBits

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

omit [Fintype T] in
theorem single_eq (h : singleBit i = singleBit j) : i=j := by
  by_contra hn
  have hh := congrFun h i
  simp [singleBit,flip_there hn,down] at hh

omit [Fintype T] in
theorem pair_eq {k : T} (h : twoBit i j = twoBit i k) : j=k := by
  have hh := congrArg (flip i) h
  rw [twoBit,twoBit,flip_twice,flip_twice] at hh
  exact single_eq hh

theorem pair_select (x : Bits T) (i : T) :
    (∑ j, if i ≠ j ∧ x = twoBit i j then (1:ℝ) else 0) =
      if count x = 2 then num (x i) else 0 := by
  by_cases h : ∃ j, i ≠ j ∧ x = twoBit i j
  · obtain ⟨j,hij,rfl⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [pair_count hij,ite_eq_left rfl,(two_entry hij i).mpr (.inl rfl)]
      simp [hij,num]
    exact fun k _ hn => ite_eq_right fun hk => hn (pair_eq hk.2.symm)
  rw [sum_eq_zero (fun j _ => ite_eq_right fun hj => h ⟨j,hj⟩)]
  split
  · rename_i hc
    have hf : x i = false := by
      by_contra! hn
      have hi : x i = true := by cases he : x i <;> simp_all
      obtain ⟨j,hj⟩ := (one_iff (flip i x)).mp (by have := drop hi;omega)
      apply h
      refine ⟨j,?_,by rw [twoBit,← hj,flip_twice]⟩
      rintro rfl
      have := congrFun hj i
      simp [hi,singleBit,down] at this
    simp [hf,num]
  rfl

theorem pair_card (x : Bits T) :
    (∑ i, ∑ j, if i ≠ j ∧ x = twoBit i j then (1:ℝ) else 0) = if count x = 2 then 2 else 0 := by
  simp_rw [pair_select]
  by_cases h : count x = 2
  · simp only [h,↓reduceIte,← count_cast];norm_num
  simp [h]

theorem single_card (x : Bits T) :
    (∑ i, if x = singleBit i then (1:ℝ) else 0) = if count x = 1 then 1 else 0 := by
  by_cases h : count x = 1
  · obtain ⟨i,rfl⟩ := (one_iff x).mp h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [h]
    exact fun j _ hn => ite_eq_right fun hh => hn (single_eq hh.symm)
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right fun hh => h ((one_iff x).mpr ⟨i,hh⟩)

end Pulse

end Kondo
