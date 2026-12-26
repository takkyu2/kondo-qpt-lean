module

public import Kondo.WickPf

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

/-- Alternating deletion, retaining the removed letter as an argument. -/
def pick (W : List J) (F : J → List J → ℝ) : ℝ :=
  List.rec (motive := fun _ => (J → List J → ℝ) → ℝ) (fun _ => 0)
    (fun i A k f => f i A - k (fun j w => f j (i::w))) W F

@[simp] theorem pick_nil (F : J → List J → ℝ) : pick [] F = 0 := rfl

theorem pick_cons (i : J) (W : List J) (F : J → List J → ℝ) :
    pick (i::W) F = F i W - pick W (fun j w => F j (i::w)) := rfl

theorem pick_cut (K : J → J → ℝ) (i : J) (W : List J) (f : List J → ℝ) :
    pick W (fun j w => K i j*f w) = cut K i W f := by
  induction W generalizing f with
  | nil => rfl
  | cons j A ih => rw [pick_cons,cut_cons,ih (fun w => f (j::w))]; rfl

theorem pick_sub (W : List J) (E F : J → List J → ℝ) :
    pick W (fun i w => E i w-F i w) = pick W E-pick W F := by
  induction W generalizing E F with
  | nil => simp
  | cons i A ih =>
    rw [pick_cons,pick_cons,pick_cons,ih (fun j w => E j (i::w)) (fun j w => F j (i::w))]
    ring

theorem pick_add (W : List J) (E F : J → List J → ℝ) :
    pick W (fun i w => E i w+F i w) = pick W E+pick W F := by
  induction W generalizing E F with
  | nil => simp
  | cons i A ih =>
    rw [pick_cons,pick_cons,pick_cons,ih (fun j w => E j (i::w)) (fun j w => F j (i::w))]
    ring

theorem pick_mul (W : List J) (c : ℝ) (F : J → List J → ℝ) :
    pick W (fun i w => c*F i w) = c*pick W F := by
  induction W generalizing F with
  | nil => simp
  | cons i A ih =>
    rw [pick_cons,pick_cons,ih (fun j w => F j (i::w)),mul_sub]

theorem pick_flip (W : List J) (F : J → J → List J → ℝ) :
    pick W (fun i w => pick w (F i)) =
      -pick W (fun j w => pick w (fun i => F i j)) := by
  induction W generalizing F with
  | nil => simp
  | cons i A ih =>
    simp only [pick_cons,pick_sub]
    rw [ih (fun x y w => F x y (i::w))]
    ring

theorem pick_cut_swap (W : List J) (K : J → J → ℝ) (i : J) (F : J → List J → ℝ) :
    pick W (fun j w => cut K i w (F j)) =
      -cut K i W (fun w => pick w F) := by
  simp only [← pick_cut]
  rw [pick_flip W (fun x y w => K i y * F x w)]
  simp only [pick_mul]

end Noise

end Kondo
