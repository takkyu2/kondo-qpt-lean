module

public import Kondo.HubPair
public import Kondo.CeilSpin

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

theorem Sharp.anchor (h : Sharp c π r u v) (hu : Bounded v s r (-1) 1)
    (q o : Bool) (x : X) (t : Bool) {i : V} {α : Tag} (hα : α ≠ 0)
    (hf : anchor c s i α S f T) :
    |v.single q o x t f [] - v.source (F-L) q o x t f []| ≤ 2*r * vol S * T := by
  have hh : min r c.δ ≤ T := by
    rcases hf.2 with h1|⟨B,_,_,_,ht⟩
    · exact (min_le_left _ _).trans (h.r1.trans h1)
    exact (min_le_right _ _).trans ((le_add_of_nonneg_right
      (sum_nonneg (fun _ _ => h.D0 _ _))).trans ht)
  have hr := h.pos
  have hd := h.δp
  have hT := (le_min hr.le hd.le).trans hh
  have hv := vol_pos S
  have ht := h.highEnd hu q hf.1 o x t
  have hb := h.anchor_base h.control hu hα q hf (o,x,t)
  rw [h.law.single,add_right_comm,add_sub_cancel_right]
  refine (abs_add_le _ _).trans ((add_le_add hb ht).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hr.le hv.le),
    show 0 ≤ r*vol S*T by positivity]

theorem Sharp.first_leg (h : Sharp c π r u v) (hu : Bounded v s r (-1) 1)
    (hf : Good s ∅ f) (q o : Bool) (x : X) (b : Bool) (i : Dir) :
    |v.single q o x b (addAt x (some i) f) []| ≤ 32*r*c.δ := by
  have hr := h.pos
  have he := h.single_bound (W := []) q (by positivity : 0 ≤ 2*r) h.δp.le (h.D0 (π x))
    (fun y => h.pin y (π x)) (h.anchor_step s (π x) (axis i))
    (fun hg o y t => h.anchor hu q o y t (axis_ne i) hg)
    (hf.first_anchor c x i) h.δp.le o x b
  exact he.trans_eq (by simp [vol];ring)

theorem Sharp.residual (h : Sharp c π r u v) (hu : Bounded v s r (-1) 1)
    (hf : Good s ∅ f) (q o : Bool) (x : X) (b : Bool) :
    |v.test (remainder (kernel L) (project (v.r.val q) f) (o,x,b))| ≤
      48*c.j*r*c.δ * ∑ y, |orientKernel L o x y| := by
  rw [h.law.external]
  let P := fun y => |orientKernel L o x y|
  have hp : 0 ≤ ∑ y, P y := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : |v.source L q o x b f []| ≤ 3*(c.j/4)*(32*r*c.δ)*(∑ y, P y) := by
    refine (abs_outer (fun y => le_refl |orientKernel L o x y|)
      (fun y => abs_dir_sg (h.j4 y) (fun i => abs_twist o (axis i) b)
        (fun i => h.first_leg hu hf q o y (flip (axis i) b) i))).trans_eq ?_
    rw [← Finset.sum_mul,mul_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₁ (h.lowEnd hu hf q o x b)).trans_eq ?_)
  unfold P
  ring

end Gas.Hub

end Kondo
