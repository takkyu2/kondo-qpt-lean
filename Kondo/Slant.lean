module

public import Kondo.RowIndex

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable (hn : n+3 = 4*m+6+h) (a : Axis)

def slot (r : Period m) : Equiv.Perm Axis :=
  if r.val % 2 = 0 then Equiv.refl _ else Equiv.swap 1 2

theorem slot_zero (r : Period m) : slot r 0 = 0 := by
  unfold slot
  split <;> simp [Equiv.swap_apply_def]

theorem slant_step (x : Panel m n) (d : Axis) (hd : d ≠ 0) :
    place (visit x d) = honeyStep (place x) (slot x.2.1 d) := by
  rcases x with ⟨s,r,q⟩
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals
    cases s <;> by_cases hr : r.val%2 = 0 <;>
      simp [visit,place,slot,hr,baseline,cell,honeyStep,slope]
    all_goals split_ands <;> abel

theorem up_shift (hr : r+1 ≠ 0) :
    (r+1).val = r.val + 1 := by
  have ht : r.val < 4*m+6 := ZMod.val_lt _
  let _ : Fact (1 < 4*m+6) := ⟨by omega⟩
  have hh := mt (ZMod.val_eq_zero (r+1)).mp hr
  rw [ZMod.val_add,ZMod.val_one] at hh ⊢
  apply Nat.mod_eq_of_lt
  by_contra h
  exact hh (by rw [show r.val+1 = 4*m+6 by omega,Nat.mod_self])

theorem up_base (hr : r+1 ≠ 0) :
    (baseline true (r+1) : ZMod (n+3)) = baseline false r := by
  simp [baseline,up_shift hr]
  split
  · rw [show (r.val+1)/2 = r.val/2 + 1 by omega,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  simp [show (r.val+1)/2 = r.val/2 by omega]

theorem up_step (hr : r+1 ≠ 0) (q : ZMod (n+3)) :
    place (true,r+1,q) = honeyStep (place (false,r,q)) 0 := by
  simp [place,cell,honeyStep,up_base hr,up_shift hr]
  abel

theorem regular_step (x : Panel m n) (ht : topRow x ≠ 0) (d : Axis) :
    place (visit x d) = honeyStep (place x) (slot x.2.1 d) := by
  by_cases hd : d = 0
  · subst d
    rw [slot_zero]
    rcases x with ⟨s,r,q⟩
    cases s
    · exact up_step ht q
    have hr : r ≠ 0 := ht
    have hl : r-1+1 ≠ 0 := by rwa [sub_add_cancel]
    have hh := up_step hl q
    rw [sub_add_cancel] at hh
    rw [hh,honey_mirror]
    simp [visit,vertical,sub_eq_add_neg]
  exact slant_step x d hd

end Mirror

end Kondo
