module

public import Kondo.NoisePick
public import Kondo.NoiseProd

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

theorem pick_congr {F E : J → List J → ℝ} (h : ∀ i w, w.length+1 = W.length → F i w = E i w) :
    pick W F = pick W E := by
  induction W generalizing F E with
  | nil => rfl
  | cons i W ih =>
    rw [pick_cons,pick_cons,h i W rfl]
    exact congrArg (_ - ·) (ih fun j w hw => h j (i::w) (by simp [hw]))

theorem pick_deriv {F : ℝ → J → List J → ℝ} {f : J → List J → ℝ}
    (h : ∀ i w, w.length+1 = W.length → HasDerivAt (fun z => F z i w) (f i w) t) :
    HasDerivAt (fun z => pick W (F z)) (pick W f) t := by
  induction W generalizing F f with
  | nil => simpa using hasDerivAt_const t (0:ℝ)
  | cons i W ih =>
    exact (h i W rfl).sub (ih (F := fun z j w => F z j (i::w)) (f := fun j w => f j (i::w))
      (fun j w hw => h j (i::w) (by simp [hw])))

def price (b t : ℝ) (a : J → ℝ) := weight (fun i => b+t*a i)

def rate (b t : ℝ) (a : J → ℝ) (W : List J) :=
  List.rec (motive := fun _ => ℝ) 0
    (fun i A c => a i*price b t a A+(b+t*a i)*c) W

theorem price_deriv (b : ℝ) (a : J → ℝ) (W : List J) (t : ℝ) :
    HasDerivAt (fun z => price b z a W) (rate b t a W) t := by
  induction W with
  | nil => exact hasDerivAt_const t (1:ℝ)
  | cons i W ih =>
    have h : HasDerivAt (fun z => b+z*a i) (a i) t := by
      simpa using ((hasDerivAt_id' t).mul_const (a i)).const_add b
    change HasDerivAt (fun z => (b+z*a i)*price b z a W)
      (a i*price b t a W+(b+t*a i)*rate b t a W) t
    convert h.mul ih using 1

end Noise

end Kondo
