module

public import Kondo.GasLink
public import Kondo.GasUsed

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

def vacuum (C : I → I → ℝ) : State X P I where
  toFun f := f (blank X P) • pf C
  map_add' f g := by simp [add_smul]
  map_smul' a f := by simp [smul_smul]

def Data.build (d : Data X P I M) (C : I → I → ℝ) : List X → State X P I :=
  List.rec (motive := fun _ => State X P I) (vacuum C) (fun x _ B => d.layer x B)

theorem Data.build_nil : d.build C [] = vacuum C := rfl

theorem Data.build_cons (x : X) (s : List X) :
    d.build C (x::s) = d.layer x (d.build C s) := rfl

variable (hc : ∀ i j, C j i = -C i j)

include hc in
theorem Data.skew_build (s : List X) : SkewState (d.build C s) := by
  induction s with
  | nil =>
    intro f U V R
    simp only [build_nil,vacuum,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
      pf_skew hc U V R]
    exact mul_left_comm _ _ _
  | cons x s ih => exact d.skew_layer ih x

include hc in
theorem Data.root_build {s : List X} (hs : s.Nodup) :
    (root C z).comp (d.build C s) = ∑ x ∈ s.toFinset, d.link C z x (d.build C s) := by
  induction s with
  | nil =>
    apply LinearMap.ext
    intro f
    simp only [build_nil,LinearMap.comp_apply,vacuum,LinearMap.coe_mk,AddHom.coe_mk,map_smul,
      List.toFinset_nil,sum_empty,LinearMap.zero_apply]
    have hz : root C z (pf C) = 0 := by ext w; rw [root_at,pf_cons,sub_self]; rfl
    rw [hz,smul_zero]
  | cons x s ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hs
    have ha := d.skew_build C hc s
    rw [build_cons,List.toFinset_cons,sum_insert (by simpa using hx),d.root_layer C z ha,ih ht,
      map_sum,add_comm,d.at_link]
    simp_rw [d.layer_link C z ha]

include hc in
theorem Data.used_build {s : List X} (hs : s.Nodup) (y : X) :
    (d.build C s).comp (used y) = if y ∈ s then d.put y (d.build C s) else 0 := by
  induction s with
  | nil =>
    apply LinearMap.ext
    intro f
    simp [build_nil,vacuum,used_apply,blank]
  | cons x s ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hs
    rw [build_cons]
    by_cases h : x = y
    · subst x
      rw [layer_at,LinearMap.add_comp,d.put_used,ih ht,ite_eq_right hx,zero_add,ite_eq_left (by simp),
        ← layer_at,d.at_put]
    rw [d.layer_used _ h,ih ht]
    simp only [List.mem_cons,or_iff_right (Ne.symm h)]
    split
    · exact d.layer_put (d.skew_build C hc s) x y
    exact map_zero _

end Gas

end Kondo
