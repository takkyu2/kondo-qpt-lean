module

public import Kondo.WickPush
public import Kondo.WickSign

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

def probe (l : Frame V C b) (Y : List I) : Family I V →ₗ[ℝ] ℝ where
  toFun F := l.push Y F [] l.vac
  map_add' F G := by simp
  map_smul' t F := by simp

def start (l : Frame V C b) (G : List I → ℝ) : Family I V :=
  fun w => G w • Pi.single l.vac (1:ℝ)

theorem probe_nil : l.probe [] F = F [] l.vac := rfl

theorem probe_cons (x : I) (Y : List I) : l.probe (x::Y) F = l.probe Y (l.put x F) := rfl

theorem probe_push (W Y : List I) : l.probe Y (l.push W F) = l.probe (W++Y) F := by
  change l.push Y _ [] l.vac = l.push (W++Y) _ [] l.vac
  rw [push_join]

theorem put_start (x : I) (G : List I → ℝ) :
    l.put x (l.start G) = l.start (fun w => G (x::w)) := by
  funext w
  simp only [put_apply,start,Matrix.mulVec_smul,l.p0,l.d0,smul_zero,zero_add]

theorem probe_start (Y : List I) (G : List I → ℝ) : l.probe Y (l.start G) = G Y := by
  induction Y generalizing G with
  | nil => simp [probe_nil,start]
  | cons y Y ih => rw [probe_cons,put_start,ih]

theorem probe_lift (x : I) (Y : List I) :
    l.probe Y (act (l.B x) F) = cut C x Y (fun w => l.probe w F) := by
  induction Y generalizing F with
  | nil => exact l.b0 x (F [])
  | cons y Y ih =>
    rw [probe_cons,lift_put,map_sub,map_smul,ih,cut_cons]
    rfl

end Frame

end Wick

end Kondo
