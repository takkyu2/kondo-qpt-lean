module

public import Kondo.WickEquation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I J : Type} {C : I → I → ℝ} {F : List I → ℝ} {U : List I}

def Flip (F : List I → ℝ) : Prop :=
  ∀ (A : List I) (x y : I) (B : List I), F (A++x::y::B) = -F (A++y::x::B)

theorem Flip.one (h : Flip F) (A : List I) (x : I) (B W : List I) :
    F (A++x::(B++W)) = (-1:ℝ)^B.length * F (A++B++x::W) := by
  induction B generalizing A with
  | nil => simp
  | cons y B ih =>
    rw [List.cons_append,h,show A++y::x::(B++W) = (A++[y])++x::(B++W) by simp,ih]
    simp [List.length_cons,pow_succ]

theorem Flip.block (h : Flip F) (U A B W : List I) :
    F (U++A++B++W) = (-1:ℝ)^(A.length*B.length) * F (U++B++A++W) := by
  induction A generalizing U with
  | nil => simp
  | cons x A ih =>
    rw [show U++(x::A) = U++[x]++A by simp,ih]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [h.one U x B (A++W),List.length_cons,add_mul,one_mul,pow_add,mul_assoc]
    simp

theorem Flip.skew (h : Flip F) : Skew F := fun A B W => h.block [] A B W

end Wick

end Kondo
