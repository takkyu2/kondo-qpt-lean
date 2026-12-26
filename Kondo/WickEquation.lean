module

public import Kondo.WickAction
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

def Skew (G : List I → ℝ) : Prop :=
  ∀ (A B R : List I), G (A++B++R) = (-1:ℝ)^(A.length*B.length) * G (B++A++R)

/-- The external field equation, with an odd interaction insertion. -/
def Equation (C : I → I → ℝ) (K : Source I) (G : List I → ℝ) : Prop :=
  ∀ x A, G (x::A) = cut C x A G + ∑ w ∈ K.support, K.coeff x w * G (w++A)

theorem Skew.swap (hg : Skew G) (A W Y : List I) (hw : (-1:ℝ)^W.length = -1) :
    G (W++(A++Y)) = (-1:ℝ)^A.length * G (A++(W++Y)) := by
  rw [← List.append_assoc,hg,pow_mul,hw,List.append_assoc]

theorem Equation.join {K : Source I} (he : Equation C K G) (hg : Skew G)
    (x : I) (A Y : List I) :
    G ((x::A)++Y) = cut C x A (fun w => G (w++Y)) +
      (-1:ℝ)^A.length * (cut C x Y (fun w => G (A++w)) +
        ∑ w ∈ K.support, K.coeff x w * G (A++(w++Y))) := by
  rw [List.cons_append,he,cut_join,smul_eq_mul,mul_add,← add_assoc,Finset.mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun w hw => ?_)
  by_cases hn : K.coeff x w = 0
  · simp [hn]
  rw [hg.swap _ _ _ (K.odd _ _ hw hn),mul_left_comm]

end Wick

end Kondo
