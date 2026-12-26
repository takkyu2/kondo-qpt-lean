module

public import Kondo.HubParity
public import Kondo.CeilBound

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

structure Pack (s : Spins π) where
  tag : Bool
  sites : Finset V
  obs : Obs X
  tail : List (Field X)
  good : Good s sites obs

def Pack.val (d : Pack s) (v : View J F L) (e : ℝ) := part e v d.tag d.obs d.tail

def mass (r e : ℝ) (W : List (Field X)) :=
  r^W.length * if shade e W = 1 then 1 else r

def Pack.w (d : Pack s) (r e m : ℝ) := m * mass r e d.tail * vol d.sites

def Pack.push (d : Pack s) (z : Field X) : Pack s := {d with tail := z::d.tail}

def Pack.mark (d : Pack s) (y : X) (i : Dir) : Pack s :=
  ⟨d.tag,insert (π y) d.sites,addAt y (some i) d.obs,d.tail,d.good.add y _⟩

omit [Fintype X] in
theorem mass_bounds (hr : 0 < r) (h1 : r ≤ 1) (e : ℝ) (W : List (Field X)) :
    r^W.length*r ≤ mass r e W ∧ mass r e W ≤ r^W.length := by
  unfold mass
  split <;> simp [mul_le_of_le_one_right (pow_nonneg hr.le W.length) h1]

theorem Pack.w_pos (d : Pack s) (hr : 0 < r) (hm : 0 ≤ m) (e : ℝ) :
    0 ≤ d.w r e m := by
  have hp := vol_pos d.sites
  unfold w mass
  split <;> positivity

theorem Pack.push_le (d : Pack s) (hr : 0 < r) (h1 : r ≤ 1) (hm : 0 ≤ m)
    (e : ℝ) (z : Field X) : (d.push z).w r e m ≤ d.w r e m := by
  have h := (mass_bounds hr h1 e (z::d.tail)).2
  rw [List.length_cons,pow_succ] at h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.trans (mass_bounds hr h1 e d.tail).1) hm) (vol_pos _).le

theorem Pack.mark_le (d : Pack s) (hr : 0 < r) (hm : 0 ≤ m) (e : ℝ)
    (y : X) (i : Dir) : (d.mark y i).w r e m ≤ 4*d.w r e m := by
  change m * mass r e d.tail * vol (insert (π y) d.sites) ≤ 4 * (m * mass r e d.tail * vol d.sites)
  rw [mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (vol_insert _ _) (by unfold mass; split <;> positivity)

theorem Pack.empty (d : Pack s) (hr : 0 < r) (hm : 0 ≤ m)
    (he : |e| = 1) (hu : Bounded v s r e m) : |d.val v e []| ≤ d.w r e m := by
  simp only [val,part,List.length_nil,pow_zero,eq_comm (a := (1:ℝ))]
  split
  · rename_i h
    rw [Pack.w,mass,ite_eq_left h,mul_one]
    exact hu d.tag d.good ((shade_one he).mp h)
  rw [abs_zero]
  exact d.w_pos hr hm e

end Gas.Hub

end Kondo
