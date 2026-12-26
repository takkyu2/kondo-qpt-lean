module

public import Kondo.GasData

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

variable [Fintype M] (d : Data X P I M) (C : I → I → ℝ) (z : I)
  {A : State X P I}

theorem pair_prependPair {G : List I → ℝ} (h : Skew G) (u v : Fork I) :
    prependPair u (prependPair v G) = prependPair v (prependPair u G) := by
  rcases u with _|⟨x,y⟩
  · rfl
  rcases v with _|⟨a,b⟩
  · rfl
  ext w
  have ht := h [a,b] [x,y] w
  norm_num at ht
  exact ht

theorem Data.put_comm (h : SkewState A) (x y : X) :
    d.put x (d.put y A) = d.put y (d.put x A) := by
  apply LinearMap.ext
  intro f
  simp only [put_at,map_sum,map_smul,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [commute,pair_prependPair (h _),smul_comm]

theorem Data.layer_put (h : SkewState A) (x y : X) :
    d.layer x (d.put y A) = d.put y (d.layer x A) := by
  rw [layer_at,layer_at,map_add,d.put_comm h]

theorem Data.at_put (A : State X P I) (x : X) :
    d.put x (d.layer x A) = d.put x A := by
  rw [layer_at,map_add]
  suffices d.put x (d.put x A) = 0 by rw [this,add_zero]
  apply LinearMap.ext
  intro f
  simp [put_at]

theorem Data.put_used (A : State X P I) (x : X) :
    (d.put x A).comp (used x) = d.put x A := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply,put_at,add_used]

theorem Data.layer_used (A : State X P I) {x y : X} (h : x ≠ y) :
    (d.layer x A).comp (used y) = d.layer x (A.comp (used y)) := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply,layer_at,LinearMap.add_apply,put_at,other_used h]

end Gas

end Kondo
