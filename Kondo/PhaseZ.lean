module

public import Kondo.DOSUpper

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

def root (j : ZMod N) := ZMod.stdAddChar j

@[simp] theorem root_zero : root (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

theorem root_add (j k : ZMod N) : root (j+k) = root j * root k :=
  AddChar.map_add_eq_mul _ _ _

@[simp] theorem root_neg (j : ZMod N) : root (-j) = conj (root j) := by
  change (ZMod.toCircle (-j) : ℂ) = conj (ZMod.toCircle j : ℂ)
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

@[simp] theorem root_norm (j : ZMod N) : ‖root j‖ = 1 := Circle.norm_coe _

theorem char_sum (j : ZMod N) :
    ∑ k : ZMod N, root (k*j) = if j = 0 then (N:ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,ZMod.card]
  have hx : root j ≠ 1 := by
    rw [← root_zero (N := N)]
    exact fun he => h (ZMod.injective_stdAddChar he)
  have ht : (∑ k : ZMod N, root (k*j)) * root j = ∑ k : ZMod N, root (k*j) := by
    simpa only [Finset.sum_mul,Equiv.coe_addRight,add_mul,one_mul,root_add] using
      Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun k => root (k*j))
  rw [ite_eq_right h]
  by_contra hn
  exact hx (mul_left_cancel₀ hn (ht.trans (mul_one _).symm))

def standing (k x y : ZMod N) := root (k*(y-x))

theorem standing_sum (x y : ZMod N) :
    ∑ k : ZMod N, standing k x y = if y = x then (N:ℂ) else 0 := by
  rw [show (fun k => standing k x y) = (fun k => root (k*(y-x))) from rfl,
    char_sum]
  simp only [sub_eq_zero]

theorem standing_shift (k x y z : ZMod N) :
    standing k x (y+z) = root (k*z) * standing k x y := by
  rw [standing,standing,← root_add]
  congr 1
  ring

end DOS

end Kondo
