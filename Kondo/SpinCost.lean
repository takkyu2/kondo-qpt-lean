module

public import Kondo.SpinScore

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

variable {η f a b : V → ℝ} {Z : Atom}

def linear (K : V → V → ℝ) (η f : V → ℝ) (i j : V) :=
  (K i j * f j) • (η i • atSite i locZ - (f i / 2) • (1 : Op V))

theorem shift_form (hk : ∀ i j, K i j = K j i) (η f : V → ℝ) :
    (-1/2:ℝ) • (score K (component η f locZ) - score K (component η 0 locZ)) =
      ∑ i, ∑ j, linear K η f i j := by
  have he : (∑ i, ∑ j, linear K η f i j) =
      ∑ i, ∑ j, ((1/2:ℝ) • (linear K η f i j + linear K η f j i)) := by
    simp only [smul_add,sum_add_distrib,← Finset.smul_sum]
    rw [sum_comm (f := fun i j => linear K η f j i)]
    module
  rw [he]
  simp only [score,← sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [linear,component,hk j i,Pi.zero_apply,zero_smul,sub_zero,
    transpose_sub,transpose_smul,transpose_one,lift_transpose,z_trans,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  module

theorem shift_cost (K : V → V → ℝ) (η f : V → ℝ) :
    (∑ i, ∑ j, linear (K - rows K) η f i j) =
      ∑ i, ∑ j, (K i j*(f j-f i)) •
        (η i • atSite i locZ - (f i/2) • (1 : Op V)) := by
  apply sum_congr rfl
  intro i _
  simp only [linear,Pi.sub_apply,sub_mul,mul_sub,sub_smul,sum_sub_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp [rows,Finset.sum_mul,Finset.sum_smul]
  · intro b _ he
    simp [rows,Ne.symm he]
  simp

end Mirror

end Kondo
