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

theorem Data.put_link (h : SkewState A) (x y : X) :
    d.put x (d.link C z y A) = d.link C z y (d.put x A) := by
  apply LinearMap.ext
  intro f
  simp only [put_at,link_at,map_sum,map_smul,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [commute,hit_prependPair (h _),smul_comm]

theorem Data.layer_link (h : SkewState A) (x y : X) :
    d.layer x (d.link C z y A) = d.link C z y (d.layer x A) := by
  rw [layer_at,layer_at,map_add,d.put_link C z h]

theorem Data.zero_link (A : State X P I) (x : X) :
    d.link C z x (d.put x A) = 0 := by
  apply LinearMap.ext
  intro f
  simp [link_at,put_at]

theorem Data.at_link (A : State X P I) (x : X) :
    d.link C z x (d.layer x A) = d.link C z x A := by
  rw [layer_at,map_add,d.zero_link,add_zero]

theorem Data.root_layer (h : SkewState A) (x : X) :
    (root C z).comp (d.layer x A) =
    d.layer x ((root C z).comp A) + d.link C z x A := by
  apply LinearMap.ext
  intro f
  simp only [layer_at,LinearMap.comp_apply,LinearMap.add_apply,put_at,link_at,map_add,map_sum,
    map_smul,root_prependPair (h _),smul_add,sum_add_distrib,add_assoc]

end Gas

end Kondo
