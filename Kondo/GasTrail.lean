module

public import Kondo.GasLeaves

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

def doubleWord (A : Series X) (x y : X) (p : Tag) (f : Obs X) (W : List (Field X)) :=
  ∑ t, sg p t * A f (whole (false,x,t)::whole (true,y,flip p t)::W.map low)

omit [Fintype X] in
theorem turn (p q : Tag) (G : Bool → Bool → ℝ) :
    (∑ t, sg p t * (sg q (flip q t) * G (flip q t) (flip p t))) =
      cross p q * ∑ u, sg (p+q) u * G u (flip (p+q) u) := by
  rw [Finset.mul_sum]
  let e : Equiv Bool Bool := ⟨flip q,flip q,flip_twice q,flip_twice q⟩
  refine Fintype.sum_equiv e _ _ fun t => ?_
  change _ = cross p q * (sg (p+q) (flip q t) * G (flip q t) (flip (p+q) (flip q t)))
  rw [flip_add,flip_twice,← mul_assoc,← mul_assoc,← sg_add,flip_twice]

omit [Fintype X] in
theorem loop (p : Tag) (a b : ℝ) :
    (∑ t, sg p t * ((if t = flip p t then a else 0) * b)) =
      (if p = 0 then 2 else 0) * a * b := by
  rw [← sg_trace,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split <;> ring

theorem follow (p : Tag) (x y : X) (f : Obs X) (W : List (Field X)) :
    (∑ t, sg p t * relay J F A false x t f (whole (true,y,flip p t)::W.map low)) =
    ∑ z, F x z * ∑ a, J z a * cross p (axis a) *
      doubleWord A z y (p+axis a) (addAt z (some a) f) W := by
  simp only [relay,orientKernel,Bool.false_eq_true,↓reduceIte,twist,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let G := fun s u => A (addAt z (some a) f) (whole (false,z,s)::whole (true,y,u)::W.map low)
  calc
    _ = F x z * J z a * ∑ t, sg p t * (sg (axis a) (flip (axis a) t) *
        G (flip (axis a) t) (flip p t)) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun t _ => by unfold G;ring
    _ = _ := by
      rw [turn]
      unfold doubleWord G
      ring

end Gas

end Kondo
