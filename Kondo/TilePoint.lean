module

public import Kondo.TileCopy
public import Kondo.CubeOrbit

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

abbrev Blocks (l : ℕ) := Axis → Fin l

def slot (n : ℕ) (a : Fin l) (x : Period m) : Period n :=
  ((a.val*(4*m+6) + x.val:ℕ):Period n)

theorem slot_val (hl : 4*n+6=l*(4*m+6)) (a : Fin l) (x : Period m) :
    (slot n a x).val = a.val*(4*m+6)+x.val := by
  apply ZMod.val_natCast_of_lt
  have hu := Nat.mul_le_mul_right (4*m+6) (show a.val+1 ≤ l from a.isLt)
  rw [add_mul,one_mul] at hu
  have hx := x.val_lt
  omega

theorem slot_injective (hl : 4*n+6=l*(4*m+6)) {a b : Fin l} {x y : Period m}
    (h : slot n a x = slot n b y) : a=b ∧ x=y := by
  have hh := congrArg ZMod.val h
  rw [slot_val hl,slot_val hl] at hh
  have hv := congrArg (· % (4*m+6)) hh
  rw [mul_comm a.val,mul_comm b.val] at hv
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt x.val_lt,Nat.mod_eq_of_lt y.val_lt] at hv
  have he : x=y := ZMod.val_injective _ hv
  subst y
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel hh)),rfl⟩

def embed (n : ℕ) (p : Blocks l × Cube m) : Cube n := fun i => slot n (p.1 i) (p.2 i)

theorem block_size (l : ℕ) : Fintype.card (Blocks l) = l^3 := by simp [Blocks,Axis]

def tiling (hl : 4*n+6=l*(4*m+6)) : Blocks l × Cube m ≃ Cube n :=
  Equiv.ofBijective (embed n) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ hh
      have he (i : Axis) : a i = b i ∧ x i = y i := slot_injective hl (congrFun hh i)
      exact Prod.ext (funext fun i => (he i).1) (funext fun i => (he i).2)
    rw [Fintype.card_prod,block_size]
    simp [Cube,Axis,Period,ZMod.card,hl,mul_pow])

theorem tiling_eq (hl : 4*n+6=l*(4*m+6)) (a : Blocks l) (x : Cube m) (i : Axis) :
    tiling hl (a,x) i = slot n (a i) (x i) := rfl

end Tiling

end Kondo
