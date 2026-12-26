module

public import Kondo.QuartDress
public import Kondo.TableRec

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {I X : Type} {G : List I → ℝ} {u : ℝ} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {φ : X → ℝ} {s : List X} {A : Series X}

variable {R : List (Mix X) → ℝ}

def countPair (x : X) (s : Bool) : List (Field X) := [(true,x,s),(false,x,s)]

def quartet (x : X) : List (Field X) :=
  [(true,x,false),(true,x,true),(false,x,true),(false,x,false)]

theorem vertex_at (h : Skew R) (u : ℝ) (x : X) (w : List (Mix X)) :
    vertex u x R w = R w + u/2 * (R ((countPair x true).map whole ++ w) +
      R ((countPair x false).map whole ++ w)) + coeff u * R ((quartet x).map whole ++ w) := by
  simp only [vertex,poly_at,density,Pi.add_apply,Pi.smul_apply,smul_eq_mul,prependPair_at,
    countPair,quartet,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  have he := (h.tail [whole (true,x,false)]).skip (whole (true,x,true)) (whole (false,x,true))
    (whole (false,x,false)) w
  simp only [List.cons_append,List.nil_append] at he
  rw [he]

theorem pair_hit (h : Skew R) (x : X) (s t : Bool) (w : List (Mix X)) :
    let W := whole (true,x,t)::whole (false,x,s)::w
    R ((countPair x true).map whole ++ W) + R ((countPair x false).map whole ++ W) =
      if s = t then R ((quartet x).map whole ++ w) else 0 := by
  have hn (r : Bool) (A : List (Mix X))
      (ha : whole (true,x,r) ∈ A ∨ whole (false,x,r) ∈ A) :
      R ((countPair x r).map whole ++ A) = 0 := by
    by_contra he
    have hs := h.nodup he
    simp [countPair] at hs
    exact ha.elim hs.1.2 hs.2.1
  have hp := pair_prependPair h (density x false) (density x true)
  have he := (h.tail [whole (true,x,false)]).skip (whole (true,x,true)) (whole (false,x,true))
    (whole (false,x,false)) w
  simp only [List.cons_append,List.nil_append] at he
  cases s <;> cases t <;> intro W <;> unfold W
  · rw [hn false _ (by simp),add_zero,ite_eq_left rfl]
    exact (congrFun hp w).trans he
  · rw [hn false _ (by simp),hn true _ (by simp)]
    simp
  · rw [hn false _ (by simp),hn true _ (by simp)]
    simp
  rw [hn true _ (by simp),zero_add,ite_eq_left rfl]
  exact he

theorem vertex_cross (h : Skew R) (u : ℝ) (x : X) (a : Dir) (w : List (Mix X)) :
    (∑ b, sg (axis a) b * vertex u x R ((legPair x a b).map whole ++ w)) =
      ∑ b, sg (axis a) b * R ((legPair x a b).map whole ++ w) := by
  have hz (s t : Bool) : R ((quartet x).map whole ++ whole (true,x,t)::whole (false,x,s)::w) = 0 := by
    by_contra he
    cases t <;> simpa [quartet] using h.nodup he
  simp only [vertex_at h,legPair,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    hz,mul_zero,add_zero,pair_hit h,mul_add,sum_add_distrib]
  have ht' := sg_trace (axis a)
  rw [ite_eq_right (axis_ne a)] at ht'
  rw [add_eq_left]
  refine Eq.trans ?_ (show (∑ b, if b = flip (axis a) b then sg (axis a) b else 0) *
    (u/2 * R ((quartet x).map whole ++ w)) = 0 by rw [ht',zero_mul])
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => by split <;> ring

end Gas.Hub

end Kondo
