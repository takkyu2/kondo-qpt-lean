module

public import Kondo.PiWalk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {m : ℕ}

theorem two_directions : (2 : Period m) ≠ 0 ∧ (2 : Period m) ≠ -2 := by
  have hn (k : ℕ) (h : 0 < k) (hk : k < 4*m+6) : (↑k : Period m) ≠ 0 := by
    intro he
    have hi := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hk,ZMod.val_zero] at hi
    omega
  refine ⟨by simpa using hn 2 (by decide) (by omega),?_⟩
  intro ht
  have hh := eq_neg_iff_add_eq_zero.mp ht
  apply hn 4 (by decide) (by omega)
  convert hh using 1
  norm_num

theorem twice (d : Six) :
    delta (m := m) d + delta d = Pi.single d.1 (if d.2 then (2:Period m) else -2) := by
  ext i
  by_cases he : i = d.1 <;> cases hs : d.2 <;> simp [delta,hs,he] <;> ring

theorem straight_inj (x : Cube m) : Function.Injective (straight x) := by
  obtain ⟨h2,h4⟩ := two_directions (m := m)
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  simp only [straight,step,add_assoc,twice] at h
  have he := congrFun (add_left_cancel h) a
  by_cases ha : a = b
  · subst b
    cases s <;> cases t <;> simp [h4,Ne.symm h4] at he ⊢
  cases s <;> simp [ha,h2] at he

theorem straight_ne (x : Cube m) (d : Six) : straight x d ≠ x := by
  intro h
  simp only [straight,step,add_assoc,twice,add_eq_left] at h
  have he := congrFun h d.1
  cases hs : d.2 <;> simp [hs,(two_directions (m := m)).1] at he

theorem cube_nearest (x : Cube m) (a : Six) (hs : 0 < s) :
    1/(s^2+7) ≤ ‖freeR (cubeJ m) s (step x a) x‖ := by
  apply nearest (cube_shell m) hs (by norm_num)
  · rw [second cube_symm,cube_sq]
    norm_num
  rw [fourth cube_symm x _ (straight_inj x) (straight_ne x) (square_action x)]
  norm_num

end Conduct

end Kondo
