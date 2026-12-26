module

public import Kondo.WickPf
public import Kondo.WickFlip

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I J : Type} {C : I → I → ℝ} {F : List I → ℝ} {U : List I}

theorem pf_adj (hc : ∀ x y, C y x = -C x y) : Flip (pf C) := by
  intro A
  induction A using (measure (fun w : List I => w.length)).wf.induction with
  | _ A ih =>
    intro x y B
    cases A with
    | nil => exact pf_flip hc x y B
    | cons z A =>
      rw [List.cons_append,List.cons_append,pf_cons,pf_cons,cut_join,cut_join]
      have h₁ : cut C z A (fun w => pf C (w++x::y::B)) =
          -cut C z A (fun w => pf C (w++y::x::B)) := by
        rw [← neg_one_smul ℝ,← cut_factor]
        refine cut_congr fun w hw => ?_
        rw [neg_one_smul]
        exact ih w (show w.length < (z::A).length by simp;omega) x y B
      have h₂ : cut C z B (fun w => pf C (A++x::y::w)) =
          -cut C z B (fun w => pf C (A++y::x::w)) := by
        rw [← neg_one_smul ℝ,← cut_factor]
        refine cut_congr fun w _ => ?_
        rw [neg_one_smul]
        exact ih A (show A.length < (z::A).length by simp) x y w
      rw [h₁,cut_cons,cut_cons,cut_cons,cut_cons,h₂]
      simp only [smul_eq_mul]
      ring

theorem pf_skew (hc : ∀ x y, C y x = -C x y) : Skew (pf C) := (pf_adj hc).skew

end Wick

end Kondo
