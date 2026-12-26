module

public import Kondo.Panel

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n : ℕ} {t b : Period m} {x y : Panel m n} {u : ℝ}

def ribbon (b r : Period m) : ℝ := if r.val < b.val then -1 else 1

theorem ribbon_sq (b r : Period m) : ribbon b r * ribbon b r = 1 := by
  unfold ribbon
  split <;> norm_num

theorem ribbon_step (b r : Period m) :
    bar 0 (r+1) = bar b (r+1) * (ribbon b r * ribbon b (r+1)) := by
  let _ : Fact (1 < 4*m+6) := ⟨by omega⟩
  have h1 : (1 : Period m).val = 1 := ZMod.val_one _
  have ht : r.val < 4*m+6 := ZMod.val_lt _
  have hb : b.val < 4*m+6 := ZMod.val_lt _
  have hs : (r+1).val = r.val+1 ∨ ((r+1).val = 0 ∧ r.val+1 = 4*m+6) := by
    rw [ZMod.val_add,h1]
    by_cases h : r.val+1 < 4*m+6
    · exact Or.inl (Nat.mod_eq_of_lt h)
    have hh : r.val+1 = 4*m+6 := by omega
    simp [hh]
  unfold bar ribbon
  simp only [← (ZMod.val_injective _).eq_iff,ZMod.val_zero]
  split_ifs <;> first | norm_num1; done | omega

theorem gauge_link (b : Period m) (u : ℝ) (x : Panel m n) (a : Axis) :
    link 0 u x a = link b u x a * (ribbon b x.2.1 * ribbon b (visit x a).2.1) := by
  by_cases ha : a = 0
  · rcases x with ⟨s,r,q⟩
    subst a
    cases s
    · simp [link,topRow,visit,vertical,ribbon_step b r,mul_assoc]
    have hh := ribbon_step b (r-1)
    rw [sub_add_cancel] at hh
    simp [link,topRow,visit,vertical,hh,sub_eq_add_neg,mul_comm,mul_assoc]
  simp [link,visit,ha,ribbon_sq]

theorem gauge_net (b : Period m) (u : ℝ) (x y : Panel m n) :
    netJ 0 u x y = netJ b u x y * (ribbon b x.2.1 * ribbon b y.2.1) := by
  unfold netJ bonds
  rw [Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : visit x a = y
  · subst y
    simp only [↓reduceIte,gauge_link b]
  simp [he]

end Mirror

end Kondo
