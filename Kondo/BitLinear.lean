module

public import Kondo.BitWord

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (o : T → ℕ)
    (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)

theorem switches_deriv (w : T → ℝ) (x : Bits T) :
    HasDerivAt (fun s : ℝ => switches x (s • w))
      (∑ i, if x = singleBit i then w i else 0) 0 := by
  let f := fun i (s : ℝ) => if x i then s * w i else 1
  let g := fun i => if x i then w i else 0
  have hf (i : T) (_ : i ∈ (univ : Finset T)) : HasDerivAt (f i) (g i) 0 := by
    cases he : x i
    · simpa [f,g,he] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    simpa [f,g,he] using (hasDerivAt_id' (0 : ℝ)).mul_const (w i)
  have he (i : T) : (∏ j ∈ univ.erase i, f j 0) • g i =
      if x = singleBit i then w i else 0 := by
    by_cases h : x = singleBit i
    · have h1 : (∏ j ∈ univ.erase i, f j 0) = 1 :=
        prod_eq_one fun j hj => by simp [f,h,singleBit,flip_there (mem_erase.mp hj).1,down]
      simp [h1,h,g,singleBit,down]
    rw [ite_eq_right h]
    by_cases hi : x i = true
    · have hj : ∃ j, j ≠ i ∧ x j = true := by
        by_contra! hn
        apply h
        funext j
        by_cases hy : j=i
        · simp [hy,hi,singleBit,down]
        simp [hn j hy,singleBit,flip_there hy,down]
      obtain ⟨j,hy,hz⟩ := hj
      rw [prod_eq_zero (mem_erase.mpr ⟨hy,mem_univ _⟩) (by simp [f,hz]),zero_smul]
    simp [g,hi]
  have hm := HasDerivAt.finsetProd hf
  simp only [he] at hm
  have hh : (∏ i, f i) = fun s : ℝ => switches x (s • w) := by
    funext s
    rw [Finset.prod_apply]
    rfl
  rw [hh] at hm
  exact hm

theorem transfer_deriv (t : ℝ) (w : T → ℝ) :
    HasDerivAt (fun s : ℝ => transfer o A C t (s • w))
      (∑ i, w i • ((historyOp o A C t (singleBit i))ᵀ * historyOp o A C t (singleBit i))) 0 := by
  simp_rw [word_sum]
  let Z := fun x => (historyOp o A C t x)ᵀ * historyOp o A C t x
  have hd := HasDerivAt.fun_sum (u := univ) (fun x _ => (switches_deriv w x).smul_const (Z x))
  simp only [sum_smul,ite_smul,zero_smul] at hd
  rw [sum_comm] at hd
  simpa [Z] using! hd

end Pulse

end Kondo
