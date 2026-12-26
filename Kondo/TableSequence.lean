module

public import Kondo.TableClock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

variable {X Y : Type}

theorem backwards_append (D : X → Op V) (x y : List X) :
    backwards D (x++y) = backwards D y * backwards D x := by
  simp [backwards]

theorem backwards_map (D : X → Op V) (g : Y → X) (y : List Y) :
    backwards D (y.map g) = backwards (fun z => D (g z)) y := by
  simp [backwards,Function.comp_def]

theorem backwards_flat (D : X → Op V) (g : Y → List X) (y : List Y) :
    backwards D (y.flatMap g) = backwards (fun z => backwards D (g z)) y := by
  induction y with
  | nil => rfl
  | cons x y ih => rw [List.flatMap_cons,backwards_append,ih,backwards_cons]

theorem backwards_motion (D : X → Op V) (A : Op V) (t : ℝ) (z : List X) :
    backwards (fun x => Slab.motion A (D x) t) z =
      Slab.motion A (backwards D z) t := by
  induction z with
  | nil => simp [backwards,motion_one]
  | cons x z ih => rw [backwards_cons,backwards_cons,ih,Growth.motion_mul]

def sequenceMat (A B : Op V) (dt : ℝ) (n : ℕ) :=
  backwards (fun i : Fin n => Slab.motion A B ((i.val:ℝ)*dt)) (List.finRange n)

theorem sequence_succ (A B : Op V) (dt : ℝ) (n : ℕ) :
    sequenceMat A B dt (n+1) = Slab.motion A B ((n:ℝ)*dt) * sequenceMat A B dt n := by
  rw [sequenceMat,List.finRange_succ_last,backwards_append,backwards_map,backwards_cons]
  simp only [backwards,List.reverse_nil,List.map_nil,List.prod_nil,one_mul,Fin.val_last,
    Fin.val_castSucc]
  rfl

theorem time_product (A B : Op V) (dt : ℝ) (n : ℕ) :
    exp ((-((n:ℝ)*dt)) • A) * sequenceMat A B dt n = (exp ((-dt) • A) * B)^n := by
  induction n with
  | zero => simp [sequenceMat,backwards]
  | succ n ih =>
    have he : exp ((-((↑(n+1):ℝ)*dt)) • A) * exp (((n:ℝ)*dt) • A) =
        exp ((-dt) • A) := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul,Nat.cast_succ,show -(((n:ℝ)+1)*dt)+(n:ℝ)*dt = -dt by ring]
    rw [sequence_succ,Slab.motion,← mul_assoc,← mul_assoc,← mul_assoc,he,
      mul_assoc (exp ((-dt) • A) * B),ih,pow_succ']

end Gas

end Kondo
