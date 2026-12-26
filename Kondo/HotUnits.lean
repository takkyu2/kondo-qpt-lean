module

public import Kondo.Rotate
public import Kondo.Rewire
public import Kondo.HopCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

def tile (o : V → ℕ) (i : V) (a b : Orb) :=
  place o i (bit a ^^ bit b) (E a b)

@[simp] theorem tile_tr (o : V → ℕ) (i : V) (a b : Orb) :
    (tile o i a b)ᵀ = tile o i b a := by
  rw [tile,tile,place_trans,E_trans,Bool.xor_comm]

theorem tile_mul (o : V → ℕ) (i : V) (a b c d : Orb) :
    tile o i a b * tile o i c d = if b = c then tile o i a d else 0 := by
  rw [tile,tile,place_mul,E_mul]
  split
  · subst c
    rw [Bool.xor_assoc,← Bool.xor_assoc (bit b),Bool.xor_self,Bool.false_xor]
    rfl
  simp

theorem place_sum {D : Type} (o : V → ℕ) (i : V) (p : Bool) (s : Finset D)
    (f : D → Atom) : place o i p (∑ a ∈ s, f a) = ∑ a ∈ s, place o i p (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,place_add,ih]

theorem tile_id (o : V → ℕ) (i : V) : ∑ a, tile o i a a = 1 := by
  have ht : ∑ a, E a a = 1 := Matrix.sum_single_one
  simp only [tile,Bool.xor_self]
  rw [← place_sum,ht,place_false,lift_one]

theorem resolution (o : V → ℕ) (i : V) {p : Bool} {C : Atom} (hc : Graded p C) :
    place o i p C = ∑ a, ∑ b, C a b • tile o i a b := by
  have he : C = ∑ a, ∑ b, C a b • E a b := by
    ext x y
    simp [Matrix.sum_apply,E,Matrix.single_apply,ite_and]
  conv_lhs => rw [he]
  simp only [place_sum,place_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hz : C a b = 0
  · simp [hz]
  have hh := graded_parity hc hz
  have hp : p = (bit a ^^ bit b) := by
    have ht : signBit p = signBit (bit a ^^ bit b) := by
      rw [sign_xor,bit_sign,bit_sign,hh,neg_mul_neg,mul_assoc,local_parity_sq,mul_one]
    cases p <;> cases hb : bit a ^^ bit b <;> simp [hb] at ht ⊢ <;> norm_num at ht
  rw [hp,tile]

end Hot

end Kondo
