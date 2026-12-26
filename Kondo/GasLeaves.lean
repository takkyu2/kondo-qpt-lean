module

public import Kondo.GasRelay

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

def project (A : Series X) (f : Obs X) (w : List (Field X)) := A f (w.map low)

omit [Fintype X] in
theorem cut_whole (F L : X → X → ℝ) (x : Field X) (W : List (Field X)) (G : List (Mix X) → ℝ) :
    cut (mixed F L) (whole x) (W.map low) G =
      cut (mixed F L) (low x) (W.map low) G := by
  induction W generalizing G with
  | nil => rfl
  | cons y W ih => rw [List.map_cons,cut_cons,cut_cons,mixed_low,mixed_right,ih]

theorem relay_sub (F L : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (f : Obs X) (w : List (Mix X)) :
    relay J F A o x t f w - relay J L A o x t f w = relay J (F-L) A o x t f w := by
  cases o <;> simp only [relay,← Finset.sum_sub_distrib,orientKernel,Pi.sub_apply] <;>
    exact sum_congr rfl fun _ _ => by simp [sub_mul]

variable (b : Balance J F L A) (o : Bool) (x : X) (t : Bool) (f : Obs X) (W : List (Field X))

include b in
theorem Balance.external :
    project A f ((o,x,t)::W) - cut (kernel L) (o,x,t) W (project A f) =
    relay J L A o x t f (W.map low) := by
  unfold project
  rw [List.map_cons,b.first L _ _ _ _ (mixed_left F L _),cut_map _ _ _ _ _ (mixed_low F L _)]
  exact add_sub_cancel_left _ _

include b in
theorem Balance.single :
    A f (whole (o,x,t)::W.map low) = project A f ((o,x,t)::W) +
      relay J (F-L) A o x t f (W.map low) := by
  rw [project,List.map_cons,b.first F _ _ _ _ (mixed_whole F L _),
    b.first L _ _ _ _ (mixed_left F L _),cut_whole,← relay_sub]
  abel

include b in
theorem Balance.double (y : X) (u : Bool) :
    A f (whole (false,x,t)::whole (true,y,u)::W.map low) =
    -A f (whole (true,y,u)::(low (false,x,t)::W.map low)) +
    (if t = u then (F-L) x y else 0) * project A f W +
    relay J (F-L) A false x t f (whole (true,y,u)::W.map low) := by
  rw [← (b.skew f).pair (low (false,x,t)),b.first F _ _ _ _ (mixed_whole F L _),
    b.first L _ _ _ _ (mixed_left F L _),cut_cons,cut_cons,cut_whole,
    mixed_whole,mixed_left,← relay_sub,project]
  simp only [smul_eq_mul,kernel,pairing,diagonalSpin,Pi.sub_apply,Bool.false_eq_true,
    ↓reduceIte]
  split <;> ring

end Gas

end Kondo
