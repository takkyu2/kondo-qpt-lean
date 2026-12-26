module

public import Kondo.WickBundle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V D : Type} [Fintype I] [Fintype V] [Fintype D]
  {C : I → I → ℝ} {b r a : ℝ} {G : D → List I → ℝ}

namespace System

open Kondo.Wick.Frame

variable (h : System C G b r) (l : Frame V C b)

def value (h : System C G b r) (l : Frame V C b) (q : D) (A Y : List I) : ℝ :=
  l.probe Y (h.run l A q)

theorem split (q : D) (x : I) (A Y : List I) :
    h.value l q (x::A) Y =
      -cut C x A (fun w => h.value l q w Y) +
      cut C x Y (h.value l q A) +
      ∑ i, h.k q x i * h.value l i.1 A (i.2.val++Y) := by
  have he := congrArg (LinearMap.proj q : Bundle I V D →ₗ[ℝ] Family I V) (h.through_run l x A)
  rw [map_neg,map_cut] at he
  simp only [LinearMap.proj_apply,op_at] at he
  rw [value,run_cons,step_at,he,map_add,map_add,map_neg,map_cut,probe_lift,map_sum]
  simp only [map_smul,smul_eq_mul,probe_push,value]
  rfl

theorem join (hs : ∀ q, Skew (G q)) (q : D) (x : I) (A Y : List I) :
    G q ((x::A)++Y) = cut C x A (fun w => G q (w++Y)) +
      (-1:ℝ)^A.length * (cut C x Y (fun w => G q (A++w)) +
        ∑ i, h.k q x i * G i.1 (A++(i.2.val++Y))) := by
  rw [List.cons_append,h.law,cut_join,smul_eq_mul,mul_add,← add_assoc,Finset.mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [(hs i.1).swap _ _ _ i.2.property.2,mul_left_comm]

theorem identify (hs : ∀ q, Skew (G q)) (q : D) (A Y : List I) :
    h.value l q A Y = phase A.length * G q (A++Y) := by
  induction A using (measure (fun w : List I => w.length)).wf.induction generalizing Y q with
  | _ A ih =>
    cases A with
    | nil => simp [value,run_nil,probe_start]
    | cons x A =>
      have h₁ : cut C x A (fun w => h.value l q w Y) =
          -(phase (A.length+1) * cut C x A (fun w => G q (w++Y))) := by
        rw [← cut_phase]
        exact cut_congr fun w hw => ih w (show w.length < (x::A).length by simp;omega) q Y
      have ht (p : D) : h.value l p A = fun w => phase A.length * G p (A++w) :=
        funext fun w => ih A (show A.length < (x::A).length by simp) p w
      rw [split,h₁,neg_neg,ht,h.join hs,List.length_cons,phase_succ]
      rw [show cut C x Y (fun w => phase A.length * G q (A++w)) =
          phase A.length * cut C x Y (fun w => G q (A++w)) from
        cut_factor C x Y (fun w => G q (A++w)) (phase A.length)]
      simp only [ht,mul_left_comm (h.k q x _) (phase A.length),← Finset.mul_sum]
      have hm : ((-1:ℝ)^A.length)^2 = 1 := by
        rw [← pow_mul,mul_comm,pow_mul]; norm_num
      linear_combination
        -(phase A.length * (cut C x Y (fun w => G q (A++w)) +
          ∑ i, h.k q x i * G i.1 (A++(i.2.val++Y)))) * hm

end System

end Wick

end Kondo
