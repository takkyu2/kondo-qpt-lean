module

public import Kondo.WalkFour

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {n : ℕ}

def triangle (x : Honey n) (d : Six) : Honey n :=
  let a : ZMod (n+3) := if d.2 then 1 else -1
  (x.1, x.2.1 + if d.1 = 1 then 0 else a,
        x.2.2 + if d.1 = 0 then 0 else if d.1 = 1 then a else -a)

theorem triangle_inj (x : Honey n) : Function.Injective (triangle x) := by
  let _ : Fact (1 < n+3) := ⟨by omega⟩
  have hn : (1:ZMod (n+3)) ≠ -1 := by
    intro he
    have hh : (2:ZMod (n+3)) = 0 := by
      rw [show (2:ZMod (n+3)) = 1+1 by norm_num]
      exact eq_neg_iff_add_eq_zero.mp he
    have ht := congrArg ZMod.val hh
    rw [show (2:ZMod (n+3)) = ((2:ℕ):ZMod (n+3)) by norm_num,
      ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at ht
    contradiction
  rintro ⟨i,s⟩ ⟨j,t⟩
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [triangle,hn,Ne.symm hn]

theorem triangle_ne (x : Honey n) (d : Six) : triangle x d ≠ x := by
  let _ : Fact (1 < n+3) := ⟨by omega⟩
  rcases x with ⟨b,x,y⟩
  rcases d with ⟨i,s⟩
  fin_cases i <;> cases s <;> simp [triangle]

theorem tri_action (x : Honey n) (u : Honey n → ℂ) :
    (hopping (honeyJ n) *ᵥ (hopping (honeyJ n) *ᵥ u)) x =
      (↑(3:ℝ) : ℂ)*u x + ∑ d, u (triangle x d) := by
  rcases x with ⟨s,x,y⟩
  cases s <;> simp [honeyJ,DOS.bonds_action,Fin.sum_univ_three,honeyStep,
    Fintype.sum_prod_type,triangle] <;> ring

theorem honey_nearest (x : Honey n) (a : Axis) (hs : 0 < s) :
    1/(s^2+5) ≤ ‖freeR (honeyJ n) s (honeyStep x a) x‖ := by
  apply nearest (honey_shell n) hs (by norm_num)
  · rw [second honey_symm,honey_sq]
    norm_num
  rw [fourth honey_symm x _ (triangle_inj x) (triangle_ne x) (tri_action x)]
  norm_num

end Conduct

end Kondo
