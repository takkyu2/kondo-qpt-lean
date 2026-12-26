module

public import Kondo.WallLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {m : ℕ} {t b : Period m} {x y : Cube m} {a : Axis}

def face (a : Axis) (b : Period m) (x : Cube m) : Cube m :=
  Function.update x a (invert (x a-b)+b)

@[simp] theorem face_axis (a : Axis) (b : Period m) (x : Cube m) :
    face a b x a = invert (x a-b)+b := by simp [face]

theorem face_off {k : Axis} (h : k ≠ a) (b : Period m) (x : Cube m) :
    face a b x k = x k := Function.update_of_ne h _ _

theorem invol (a : Axis) (b : Period m) : Function.Involutive (face a b) := by
  intro x
  funext k
  by_cases h : k = a
  · simp [h]
  simp [face_off h]

theorem face_cut (a : Axis) (b : Period m) (x : Cube m) :
    inside (face a b x a - b) ↔ ¬inside (x a-b) := by simp [inv_out]

theorem face_sign (a : Axis) (b : Period m) (x : Cube m) :
    stagger (face a b x a) = -stagger (x a) := by
  rw [face_axis,invert,sub_eq_add_neg,stagger_add,stagger_add,stagger_neg,stagger_neg,
    sub_eq_add_neg,stagger_add,stagger_neg]
  have he : stagger (1 : Period m) = -1 := by
    simp [stagger,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega : 1 < 4*m+6)]
  rw [he]
  linear_combination -stagger (x a) * phase2 b

theorem face_color (a : Axis) (b : Period m) (x : Cube m) :
    cubeColor (face a b x) = -cubeColor x := by
  unfold cubeColor
  rw [← mul_prod_erase univ _ (mem_univ a),face_sign,
    ← mul_prod_erase univ (fun k => stagger (x k)) (mem_univ a),neg_mul]
  congr 2
  exact prod_congr rfl fun _ hk => by rw [face_off (mem_erase.mp hk).1]

theorem face_gauge (a : Axis) (b : Period m) (x : Cube m) (k : Axis) :
    gauge (face a b x) k = if a < k then -gauge x k else gauge x k := by
  have he : (∏ i ∈ univ.erase a, if i < k then stagger (face a b x i) else 1) =
      ∏ i ∈ univ.erase a, if i < k then stagger (x i) else 1 := by
    exact prod_congr rfl fun i hi => by rw [face_off (mem_erase.mp hi).1]
  unfold gauge
  rw [← mul_prod_erase univ _ (mem_univ a),he,face_sign,
    ← mul_prod_erase univ (fun i => if i < k then stagger (x i) else 1) (mem_univ a)]
  split <;> simp

end Mirror

end Kondo
