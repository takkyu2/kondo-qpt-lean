module

public import Kondo.WickRead
public import Kondo.WickAction

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

namespace Frame

variable (l : Frame V C b) (F : Family I V)

variable (K : Source I)

def evolve (l : Frame V C b) (K : Source I) (G : List I → ℝ) (A : List I) : Family I V :=
  List.rec (motive := fun _ => Family I V) (l.start G) (fun x _ q => l.transfer K x q) A

theorem evolve_cons (x : I) (A : List I) :
    l.evolve K G (x::A) = l.transfer K x (l.evolve K G A) := rfl

theorem evolve_nil : l.evolve K G [] = l.start G := rfl

theorem lower_evolve (x : I) (A : List I) :
    act (l.D x) (l.evolve K G A) = -cut C x A (l.evolve K G) := by
  induction A with
  | nil =>
    rw [evolve_nil,cut_nil,neg_zero]
    funext w
    simp [act_apply,start,Matrix.mulVec_smul,l.d0]
  | cons y A ih =>
    rw [evolve_cons,lower_transfer,ih,l.skew x y,neg_smul,map_neg,map_cut,cut_cons]
    simp only [evolve_cons]
    abel

def value (l : Frame V C b) (K : Source I) (G : List I → ℝ) (A Y : List I) : ℝ :=
  l.probe Y (l.evolve K G A)

theorem split (x : I) (A Y : List I) :
    l.value K G (x::A) Y =
      -cut C x A (fun w => l.value K G w Y) +
      cut C x Y (l.value K G A) +
      ∑ w ∈ K.support, K.coeff x w * l.value K G A (w++Y) := by
  rw [value,evolve_cons,transfer_apply,lower_evolve,map_add,map_add,map_neg,map_cut,
    probe_lift,correction_apply,map_sum]
  simp only [map_smul,smul_eq_mul,probe_push,value]
  rfl

end Frame

end Wick

end Kondo
