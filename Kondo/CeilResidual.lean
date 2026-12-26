module

public import Kondo.CeilAnchor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

variable {c : Rates X V}

theorem Fits.first_leg (k : Fits c π r v) (hx : v.r.Exact) (hu : Bounded v s r (-1) 1)
    (hf : Good s ∅ f) (q o : Bool) (x : X) (b : Bool) (u : Dir) :
    |v.single q o x b (addAt x (some u) f) []| ≤ 16*r*c.δ := by
  have h := k.single_bound (W := []) q k.pos.le k.δp.le (k.D0 (π x))
    (fun y => k.pin y (π x)) (k.anchor_step s (π x) (axis u))
    (fun hg o y t => by
      rw [View.single_eq _ _ _ _ _ _ _ hx,add_sub_cancel_right]
      exact k.anchor_base (k.exact_control hx) hu (axis_ne u) q hg (o,y,t))
    (hf.first_anchor c x u) k.δp.le o x b
  exact h.trans_eq (by simp [vol];ring)

theorem Fits.residual (k : Fits c π r v) (hx : v.r.Exact) (hu : Bounded v s r (-1) 1)
    (hf : Good s ∅ f) (q o : Bool) (x : X) (b : Bool) :
    |v.test (Wick.remainder (kernel L) (project (v.r.val q) f) (o,x,b))| ≤
      48*c.j*r*c.δ * ∑ y, |orientKernel L o x y| := by
  rw [View.external _ _ _ _ _ _ hx]
  refine (abs_outer (fun y => le_refl |orientKernel L o x y|)
    (fun y => abs_dir_sg (k.exchange y) (fun u => abs_twist o (axis u) b)
      (fun u => k.first_leg hx hu hf q o y (flip (axis u) b) u))).trans_eq ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Gas

end Kondo
