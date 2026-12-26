module

public import Kondo.GasResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

variable [Fintype X] {J : X → Dir → ℝ} {φ : X → ℝ} {F L : X → X → ℝ}
  {A B : Series X} {s : List X}

def orientKernel (K : X → X → ℝ) (o : Bool) (x y : X) := if o then K y x else K x y
def twist (o : Bool) (p : Tag) (s : Bool) := if o then sg p s else sg p (flip p s)

@[simp] theorem abs_twist (o : Bool) (p : Tag) (s : Bool) : |twist o p s| = 1 := by
  cases o <;> simp [twist]

def relay (J : X → Dir → ℝ) (K : X → X → ℝ) (A : Series X) (o : Bool)
    (x : X) (t : Bool) (f : Obs X) (w : List (Mix X)) :=
  ∑ y, orientKernel K o x y * ∑ a, J y a * twist o (axis a) t *
    A (addAt y (some a) f) (whole (o,y,flip (axis a) t)::w)

omit [Fintype X] in
theorem hit_spin (C : Mix X → Mix X → ℝ) (K : X → X → ℝ)
    (z : Mix X) (o : Bool) (x : X) (t : Bool)
    (h : ∀ y, C z (whole y) = kernel K (o,x,t) y) (y : X) (p : Tag) (G : List (Mix X) → ℝ)
    (w : List (Mix X)) :
    (∑ s : Bool, sg p s * hit C z (some (dart y p s)) G w) =
      orientKernel K o x y * (twist o p t * G (whole (o,y,flip p t)::w)) := by
  simp only [dart,hit_at,h,kernel,pairing,diagonalSpin]
  have hf (s : Bool) : t = flip p s ↔ s = flip p t := by
    constructor <;> rintro rfl <;> simp [flip_twice]
  cases o
  · simp [hf,orientKernel,twist,mul_left_comm]
  · simp [orientKernel,twist,mul_left_comm]

omit [Fintype X] in
theorem link_spin (C : Mix X → Mix X → ℝ) (K : X → X → ℝ)
    (z : Mix X) (o : Bool) (x : X) (t : Bool)
    (h : ∀ y, C z (whole y) = kernel K (o,x,t) y) (y : X) (f : Obs X) (w : List (Mix X)) :
    (input J 0).link C z y A f w =
    orientKernel K o x y * ∑ a, J y a * twist o (axis a) t *
      A (addAt y (some a) f) (whole (o,y,flip (axis a) t)::w) := by
  rw [Data.link_at,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [input,Option.map_none,Option.map_some,Pi.zero_apply,zero_smul,zero_add,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hit_spin C K z o x t h,mul_left_comm]

theorem Balance.first (b : Balance J F L A) (K : X → X → ℝ) (z : Mix X) (o : Bool)
    (x : X) (t : Bool) (h : ∀ y, mixed F L z (whole y) = kernel K (o,x,t) y)
    (f : Obs X) (w : List (Mix X)) :
    A f (z::w) = cut (mixed F L) z w (A f) + relay J K A o x t f w := by
  have he := congrFun (DFunLike.congr_fun (b.eq z) f) w
  simp only [LinearMap.comp_apply,root_at,LinearMap.sum_apply,Finset.sum_apply,
    link_spin _ _ _ _ _ _ h] at he
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp he

end Gas

end Kondo
