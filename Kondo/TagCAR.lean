module

public import Kondo.ShearTrace
public import Kondo.Modes
public import Kondo.Balance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {o : T → ℕ}

theorem switches_parity (x : Bits T) (i : T) : sProd (flip i x) = -sProd x := by
  have he : sProd x * sProd (flip i x) = -1 :=
    switches_flip x (f := fun _ => -1) (by intro; norm_num) i
  rw [← one_mul (sProd (flip i x)),← sProd_sq x,mul_assoc,he,mul_neg_one]

theorem odd (o : T → ℕ) (i : T) (b : Bool) :
    mode o i b * stripe T = -(stripe T * mode o i b) := by
  ext x y
  rw [stripe,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.diagonal_mul]
  simp only [mode,of_apply]
  split_ifs with _ h
  · subst y
    rw [switches_parity,mul_neg,mul_comm]
  · simp
  · simp

theorem nil_mode (o : T → ℕ) (i : T) (b : Bool) :
    mode o i b * mode o i b = 0 := by
  ext x y
  rw [mode_mul]
  by_cases h : x i = b <;> simp [mode,h]

theorem ann_ext (ho : Function.Injective o) : Exterior (fun i => mode o i false) := by
  refine ⟨fun i => nil_mode _ i _,?_,?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j; simp [nil_mode]
    exact mode_opp ho hij _ _
  · intro i j hij
    rw [mode_trans]
    exact mode_opp ho hij _ _

theorem contraction (ho : Function.Injective o) (i j : T) :
    mode o i false * (mode o j true * stripe T) - (mode o j true * stripe T) * mode o i false =
    if i = j then stripe T else 0 := by
  rw [← mul_assoc,mul_assoc (mode _ j _),← neg_eq_iff_eq_neg.mpr (odd o i false),
    mul_neg,← mul_assoc,sub_neg_eq_add,← add_mul]
  split
  · subst j; rw [mode_vac,mode_occ,sub_add_cancel,one_mul]
  · rename_i h
    rw [mode_opp ho h,neg_add_cancel,zero_mul]

end Pulse

end Kondo
