module

public import Kondo.Panel

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n : ℕ} {t b : Period m} {x y : Panel m n} {u : ℝ}

def opposite (b r : Period m) := invert (r-b) + b

def reverseRow (b : Period m) (x : Panel m n) : Panel m n :=
  (!x.1,opposite b x.2.1,x.2.2)

def front (b : Period m) (x : Panel m n) := inside (x.2.1 - b)

theorem opp_slope (b r : Period m) :
    (slope (opposite b r) : ZMod (n+3)) = -slope r := by
  have hv : stagger (opposite b r) = -stagger r := by
    have h1 : stagger (-1 : Period m) = -1 := by
      rw [stagger,ZMod.val_neg_one,ite_eq_right (by omega)]
    simp only [opposite,invert,sub_eq_add_neg,stagger_add,stagger_neg]
    rw [show stagger (1 : Period m) = -1 by rwa [stagger_neg] at h1]
    nlinarith only [congrArg (fun s => s*stagger r) (phase2 b)]
  unfold slope
  unfold stagger at hv
  split_ifs at hv ⊢ <;> norm_num at *

theorem opposite_invol (b : Period m) :
    Function.Involutive (@reverseRow m n b) := by
  intro x
  simp [reverseRow,opposite]

theorem opposite_out (b : Period m) (x : Panel m n) :
    front b (reverseRow b x) ↔ ¬ front b x := by
  simp [front,reverseRow,opposite,inv_out]

theorem visit_commute (b : Period m) (x : Panel m n) (a : Axis) :
    visit (reverseRow b x) a = reverseRow b (visit x a) := by
  rcases x with ⟨s,r,q⟩
  cases s <;> fin_cases a <;> simp [visit,vertical,reverseRow,opp_slope]
  all_goals unfold opposite invert; abel

theorem link_commute (b : Period m) (u : ℝ) (x : Panel m n) (a : Axis) :
    link b u (reverseRow b x) a = link b u x a := by
  have he : topRow (reverseRow b x) = b ↔ topRow x = b := by
    cases hx : x.1 <;> simp [topRow,reverseRow,hx,opposite,invert]
    all_goals constructor <;> intro h <;> linear_combination -h
  simp only [link,bar,he]

theorem net_commute (b : Period m) (u : ℝ) (x y : Panel m n) :
    netJ b u (reverseRow b x) (reverseRow b y) = netJ b u x y := by
  simp only [netJ,bonds,visit_commute,link_commute,(opposite_invol b).injective.eq_iff]
  exact sum_congr rfl fun a _ => by by_cases h : visit x a = y <;> simp [h]

end Mirror

end Kondo
