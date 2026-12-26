module

public import Kondo.WickSystem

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

abbrev Bundle (I V D : Type) := D → Family I V

def op (M : Matrix V V ℝ) : Bundle I V D →ₗ[ℝ] Bundle I V D :=
  LinearMap.pi fun q => (Frame.act M).comp (LinearMap.proj q)

def step (h : System C G b r) (l : Frame V C b) (x : I) : Bundle I V D →ₗ[ℝ] Bundle I V D :=
  LinearMap.pi fun q => ((Frame.act (l.D x) + Frame.act (l.B x)).comp (LinearMap.proj q)) +
    ∑ i : Tip I D, h.k q x i • (l.push i.2.val).comp (LinearMap.proj i.1)

def run (h : System C G b r) (l : Frame V C b) : List I → Bundle I V D :=
  List.rec (motive := fun _ => Bundle I V D) (fun q => l.start (G q)) (fun x _ z => h.step l x z)

variable (F : Bundle I V D)

omit [Fintype I] [Fintype D] in
theorem op_at (M : Matrix V V ℝ) (q : D) : op M F q = Frame.act M (F q) := rfl

theorem step_at (x : I) (q : D) :
    h.step l x F q = Frame.act (l.D x) (F q) + Frame.act (l.B x) (F q) +
      ∑ i : Tip I D, h.k q x i • l.push i.2.val (F i.1) := by
  simp only [step,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,LinearMap.smul_apply]

theorem through_step (x y : I) :
    op (l.D y) (h.step l x F) = C x y • F - h.step l x (op (l.D y) F) := by
  funext q
  rw [op_at,step_at,map_add,map_add,map_sum,Pi.sub_apply,Pi.smul_apply,step_at]
  have hp (i : Tip I D) : (-1:ℝ)^i.2.val.length = -1 := i.2.property.2
  simp only [map_smul,lower_push,hp,neg_one_smul,smul_neg,sum_neg_distrib,op_at]
  funext w
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.add_apply,act_apply,Matrix.mulVec_mulVec,
    l.dd y x,l.db y x,Matrix.neg_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec]
  abel

theorem run_nil (q : D) : h.run l [] q = l.start (G q) := rfl

theorem run_cons (x : I) (A : List I) : h.run l (x::A) = h.step l x (h.run l A) := rfl

theorem through_run (x : I) (A : List I) :
    op (l.D x) (h.run l A) = -cut C x A (h.run l) := by
  induction A with
  | nil =>
    rw [cut_nil,neg_zero]
    funext q w
    simp [op_at,run_nil,act_apply,start,Matrix.mulVec_smul,l.d0]
  | cons y A ih =>
    rw [run_cons,through_step,ih,l.skew x y,neg_smul,map_neg,map_cut,cut_cons]
    simp only [run_cons]
    abel

end System

end Wick

end Kondo
