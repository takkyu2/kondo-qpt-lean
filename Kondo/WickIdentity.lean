module

public import Kondo.WickMove
public import Kondo.WickEquation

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

variable {K : Source I}

theorem identify (l : Frame V C b) (hg : Skew G) (he : Equation C K G)
    (A Y : List I) :
    l.value K G A Y = phase A.length * G (A++Y) := by
  induction A using (measure (fun w : List I => w.length)).wf.induction generalizing Y with
  | _ A ih =>
    cases A with
    | nil => simp [value,evolve_nil,probe_start]
    | cons x A =>
      have h₁ : cut C x A (fun w => l.value K G w Y) =
          -(phase (A.length+1) * cut C x A (fun w => G (w++Y))) := by
        rw [← cut_phase]
        exact cut_congr fun w hw => ih w (show w.length < (x::A).length by simp;omega) Y
      have ht : l.value K G A = fun w => phase A.length * G (A++w) :=
        funext fun w => ih A (show A.length < (x::A).length by simp) w
      rw [split,h₁,neg_neg,ht,he.join hg,List.length_cons,phase_succ]
      rw [show cut C x Y (fun w => phase A.length * G (A++w)) =
          phase A.length * cut C x Y (fun w => G (A++w)) from
        cut_factor C x Y (fun w => G (A++w)) (phase A.length)]
      simp only [mul_left_comm (K.coeff x _) (phase A.length),← Finset.mul_sum]
      have h : ((-1:ℝ)^A.length)^2 = 1 := by
        rw [← pow_mul,mul_comm,pow_mul]; norm_num
      linear_combination
        -(phase A.length * (cut C x Y (fun w => G (A++w)) +
          ∑ w ∈ K.support, K.coeff x w * G (A++(w++Y)))) * h

end Frame

end Wick

end Kondo
