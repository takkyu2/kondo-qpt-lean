module

public import Kondo.WickCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I J : Type} {C : I → I → ℝ} {F : List I → ℝ} {U : List I}

/-- Wick functional on arbitrary words, with the pairing already
incorporating the order of the imaginary-time legs. -/
def pf (C : I → I → ℝ) : List I → ℝ :=
  (measure (fun w : List I => w.length)).wf.fix (C := fun _ => ℝ)
    (fun A k => match A with
      | [] => 1
      | x::B => cut C x B (fun w => if h : w.length < (x::B).length then k w h else 0))

@[simp] theorem pf_nil (C : I → I → ℝ) : pf C [] = 1 := by rw [pf,WellFounded.fix_eq]

theorem pf_cons (C : I → I → ℝ) (x : I) (A : List I) : pf C (x::A) = cut C x A (pf C) := by
  rw [pf,WellFounded.fix_eq]
  apply cut_congr
  intro w hw
  exact dite_eq_left (by simp; omega)

theorem cut_sub (C : I → I → ℝ) (x : I) (A : List I) (f g : List I → ℝ) :
    cut C x A (fun w => f w - g w) = cut C x A f - cut C x A g := by
  induction A generalizing f g with
  | nil => simp
  | cons y A ih =>
    rw [cut_cons,cut_cons,cut_cons,smul_sub,ih (fun w => f (y::w)) (fun w => g (y::w))]
    abel

theorem cut_cut (C : I → I → ℝ) (x y : I) (A : List I) (f : List I → ℝ) :
    cut C x A (fun w => cut C y w f) = -cut C y A (fun w => cut C x w f) := by
  induction A generalizing f with
  | nil => simp
  | cons z A ih =>
    rw [cut_cons,cut_cons]
    simp only [cut_cons,cut_sub,cut_factor,ih (fun w => f (z::w))]
    abel

theorem pf_flip (hc : ∀ x y, C y x = -C x y) (x y : I) (A : List I) :
    pf C (x::y::A) = -pf C (y::x::A) := by
  rw [pf_cons,pf_cons C y (x::A),cut_cons,cut_cons,hc x y,neg_smul]
  simp only [pf_cons]
  rw [cut_cut]
  abel

end Wick

end Kondo
