module

public import Kondo.BlochChar
public import Kondo.RevGrid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}

def tri (a b c : ℂ) (j : Torus N) := a + b*root j.1 + c*root j.2

def score (N : ℕ) [NeZero N] (n : ℕ) (a b c : ℂ) :=
  DOS.avg (fun j : Torus N => rev j ^ n * ‖tri a b c j‖^2)

theorem swap_right (N n : ℕ) [NeZero N] (a b c : ℂ) :
    score N n a b c = score N n a c b := by
  unfold score DOS.avg
  rw [← Equiv.sum_comp (Equiv.prodComm _ _) (fun j => rev j^n * ‖tri a b c j‖^2)]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp [rev,band,honeyF,tri,add_right_comm]

def turn (N : ℕ) : Equiv.Perm (Torus N) where
  toFun x := (-x.1,x.2-x.1)
  invFun x := (-x.1,x.2-x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem turned (j : Torus N) (a b c : ℂ) : ‖tri a b c (turn N j)‖ = ‖tri b a c j‖ := by
  have he : tri a b c (turn N j)*root j.1 = tri b a c j := by
    simp only [tri,turn,Equiv.coe_fn_mk,sub_eq_add_neg,root_add,root_neg]
    have hu : root j.1 * conj (root j.1) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm]
      norm_num
    linear_combination (b+c*root j.2)*hu
  rw [← he,norm_mul,root_norm,mul_one]

theorem swap_left (N n : ℕ) [NeZero N] (a b c : ℂ) :
    score N n a b c = score N n b a c := by
  have hh (j : Torus N) : rev (turn N j) = rev j := by
    have he : honeyF = tri (N := N) 1 1 1 := by ext; simp [honeyF,tri]
    rw [rev,rev,band,band,he,turned]
  unfold score DOS.avg
  rw [← Equiv.sum_comp (turn N) (fun j => rev j^n * ‖tri a b c j‖^2)]
  simp only [hh,turned]

end Radial

end Kondo
