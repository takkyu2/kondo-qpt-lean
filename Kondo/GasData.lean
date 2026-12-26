module

public import Kondo.GasConfig
public import Kondo.GasInsert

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

abbrev WordOp (I : Type) := Module.End ℝ (List I → ℝ)
abbrev Step (X P I : Type) := Module.End ℝ (State X P I)

def move (x : X) (p : P) (L : WordOp I) : Step X P I where
  toFun A := L.comp (A.comp (addAt x p))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def SkewState (A : State X P I) : Prop := ∀ f, Skew (A f)

structure Data (X P I M : Type) where
  mark : M → P
  fork : X → M → Fork I
  amp : X → M → ℝ

variable [Fintype M] (d : Data X P I M) (C : I → I → ℝ) (z : I) (A : State X P I)

def Data.put (d : Data X P I M) (x : X) : Step X P I :=
  ∑ m, d.amp x m • move x (d.mark m) (prependPair (d.fork x m))

def Data.link (d : Data X P I M) (C : I → I → ℝ) (z : I) (x : X) : Step X P I :=
  ∑ m, d.amp x m • move x (d.mark m) (hit C z (d.fork x m))

def Data.layer (d : Data X P I M) (x : X) : Step X P I := LinearMap.id + d.put x

theorem Data.layer_at (x : X) : d.layer x A = A + d.put x A := rfl

theorem Data.put_at (x : X) (f : Test X P) :
    d.put x A f = ∑ m, d.amp x m • prependPair (d.fork x m) (A (addAt x (d.mark m) f)) := by
  simp only [put,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem Data.link_at (x : X) (f : Test X P) :
    d.link C z x A f = ∑ m, d.amp x m • hit C z (d.fork x m) (A (addAt x (d.mark m) f)) := by
  simp only [link,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem Data.skew_layer {A : State X P I} (h : SkewState A) (x : X) :
    SkewState (d.layer x A) := by
  intro f U V R
  rw [layer_at,LinearMap.add_apply,put_at]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h f U V R,
    prependPair_skew (h _) _ U V R,mul_add,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun m _ => mul_left_comm _ _ _)

end Gas

end Kondo
