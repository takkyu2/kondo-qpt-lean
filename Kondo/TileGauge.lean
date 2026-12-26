module

public import Kondo.TilePoint

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem slot_color (hl : 4*n+6=l*(4*m+6)) (a : Fin l) (x : Period m) :
    stagger (slot n a x) = stagger x := by
  rw [stagger,stagger,slot_val hl,mul_comm a.val,
    show (4*m+6)*a.val = 2*((2*m+3)*a.val) by ring,Nat.mul_add_mod]

theorem tile_color (hl : 4*n+6=l*(4*m+6)) :
    label (tiling hl) cubeColor = cubeColor := by
  funext i
  obtain ⟨⟨a,x⟩,rfl⟩ := (tiling hl).surjective i
  simp only [label,Equiv.symm_apply_apply,cubeColor,tiling_eq,slot_color hl]

theorem tile_gauge (hl : 4*n+6=l*(4*m+6)) (a : Blocks l) (x : Cube m) (b : Axis) :
    gauge (tiling hl (a,x)) b = gauge x b := by
  simp only [gauge,tiling_eq,slot_color hl]

def edge (m : ℕ) (b : Bool) : Period m := if b then -1 else 0

theorem slot_step (a : Fin l) (n : ℕ) (x : Period m) (b : Bool) (hx : x ≠ edge m b) :
    slot n a (x + if b then 1 else -1) = slot n a x + if b then 1 else -1 := by
  have : Fact (1 < 4*m+6) := ⟨by omega⟩
  have h₁ : (1 : Period m).val = 1 := ZMod.val_one _
  have h₂ := x.val_lt
  cases b
  · have hn : x.val ≠ 0 := by
      intro h
      apply hx
      exact ZMod.val_injective _ (h.trans ZMod.val_zero.symm)
    simp only [Bool.false_eq_true,↓reduceIte,← sub_eq_add_neg,slot,ZMod.val_sub (by omega : (1:Period m).val ≤ x.val),
      h₁,Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ x.val),Nat.cast_one]
    ring
  have hn : x.val ≠ 4*m+5 := by
    intro h
    apply hx
    exact ZMod.val_injective _ (h.trans (ZMod.val_neg_one _).symm)
  simp only [↓reduceIte,slot,ZMod.val_add_of_lt (by omega : x.val+(1:Period m).val < 4*m+6),
    h₁,Nat.cast_add,Nat.cast_one]
  ring

theorem through (hl : 4*n+6=l*(4*m+6)) (d : Blocks l) (x : Cube m) (a : Axis × Bool)
    (hx : x a.1 ≠ edge m a.2) :
    tiling hl (d,step x a) = step (tiling hl (d,x)) a := by
  funext i
  by_cases hi : i=a.1
  · subst i
    simpa only [tiling_eq,step,Pi.add_apply,delta,Pi.single_eq_same] using slot_step (d a.1) n (x a.1) a.2 hx
  simp [tiling_eq,step,delta,hi]

end Tiling

end Kondo
