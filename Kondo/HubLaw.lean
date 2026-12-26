module

public import Kondo.CeilRates

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L K : X → X → ℝ} {u r e m a T : ℝ} {s : Spins π} {S : Finset V}
  {f : Obs X} {W A : List (Field X)} {v : View J F L} {c : Rates X V}
  {q o t : Bool} {x y : X} {B : Series X}

def cubic (o : Bool) (x : X) (t : Bool) : List (Field X) :=
  [(o,x,t),(true,x,!t),(false,x,!t)]

def extra (u : ℝ) (K : X → X → ℝ) (B : Series X) (o : Bool)
    (x : X) (t : Bool) (f : Obs X) (w : List (Mix X)) :=
  ∑ y, orientKernel K o x y * u *
    (B f (whole (o,y,t)::w) / 2 - B f ((cubic o y t).map whole ++ w))

/-- The Schwinger-Dyson equation of the half-filled interaction. -/
structure Equation (J : X → Dir → ℝ) (F L : X → X → ℝ) (u : ℝ) (B : Series X) : Prop where
  skew : SkewState B
  first : ∀ (K : X → X → ℝ) (z : Mix X) o x t,
    (∀ y, mixed F L z (whole y) = kernel K (o,x,t) y) →
    ∀ f w, B f (z::w) = cut (mixed F L) z w (B f) + relay J K B o x t f w +
      extra u K B o x t f w

def Law (u : ℝ) (h : BaseResponse J F L) := ∀ q, Equation J F L u (h.val q)

theorem extra_sub (u : ℝ) (F L : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (f : Obs X) (w : List (Mix X)) :
    extra u F B o x t f w - extra u L B o x t f w = extra u (F-L) B o x t f w := by
  cases o <;> simp only [extra,← Finset.sum_sub_distrib,orientKernel,Pi.sub_apply] <;>
    exact sum_congr rfl fun _ _ => by simp [sub_mul]

omit [Fintype X] in
theorem cut_diff (F L : X → X → ℝ) (z : Field X) (A W : List (Field X))
    (G : List (Mix X) → ℝ) :
    cut (mixed F L) (whole z) (A.map whole ++ W.map low) G -
    cut (mixed F L) (low z) (A.map whole ++ W.map low) G =
    cut (kernel (F-L)) z A (fun U => G (U.map whole ++ W.map low)) := by
  induction A generalizing G with
  | nil => simp [cut_whole]
  | cons y A ih =>
    rw [List.map_cons,List.cons_append,cut_cons,cut_cons,cut_cons,mixed_whole,mixed_left,
      ← kernel_sub,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    have h := ih (fun w => G (whole y::w))
    simp only [List.map_cons,List.cons_append]
    linear_combination -h

theorem Equation.front (b : Equation J F L u B) (o : Bool) (x : X)
    (t : Bool) (f : Obs X) (A W : List (Field X)) :
    let z := (o,x,t)
    let h := fun U : List (Field X) => B f (U.map whole ++ W.map low)
    let w := A.map whole ++ W.map low
    remainder (kernel (F-L)) h z A =
      (-1:ℝ)^A.length * B f (A.map whole ++ low z::W.map low) +
        relay J (F-L) B o x t f w + extra u (F-L) B o x t f w := by
  intro z h w
  have hh := b.first F (whole z) o x t (mixed_whole F L z) f w
  have hl := b.first L (low z) o x t (mixed_left F L z) f w
  have he := b.skew f [low z] (A.map whole) (W.map low)
  simp only [List.cons_append,List.nil_append,List.append_assoc,List.length_singleton,
    one_mul,List.length_map] at he
  rw [remainder,← relay_sub,← extra_sub]
  change B f (whole z::w) - _ = _
  rw [hh,← he]
  change _ = B f (low z::w) + _ + _
  rw [hl]
  unfold h w
  rw [← cut_diff]
  ring

theorem Equation.external (b : Equation J F L u B) (o : Bool) (x : X)
    (t : Bool) (f : Obs X) (W : List (Field X)) :
    remainder (kernel L) (project B f) (o,x,t) W =
      relay J L B o x t f (W.map low) + extra u L B o x t f (W.map low) := by
  unfold remainder project
  rw [List.map_cons,b.first L _ _ _ _ (mixed_left F L _),cut_map _ _ _ _ _ (mixed_low F L _)]
  ring

end Gas.Hub

end Kondo
