module

public import Kondo.HubClose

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

theorem Stage.odd (h : Stage c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f)
    (hw : shade e W = -1) (hA : (-1:ℝ)^A.length = -1) :
    |read v q f W A| ≤ m * r^W.length * vol S * r * 12^A.length := by
  have hb := h.read_bound hm he hu q hf (hA.trans hw.symm)
  rw [mass,hw,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)] at hb
  exact hb.trans_eq (by ring)

theorem Stage.even (h : Stage c π r u v) (hm : 1 ≤ m) (hu : Bounded v s r e m)
    (q : Bool) (hf : Good s S f) (hw : (-1:ℝ)^W.length = e)
    (hA : (-1:ℝ)^A.length = 1) :
    |read v q f W A| ≤ m * r^W.length * vol S * 12^A.length := by
  have he : |e| = 1 := by rw [← hw]; simp [abs_pow]
  have hd := (shade_one he).mpr hw
  have hb := h.read_bound hm he hu q hf (hA.trans hd.symm)
  rwa [mass,ite_eq_left hd,mul_one] at hb

theorem abs_toss (K H : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (G : List (Field X) → ℝ) (A : List (Field X)) (b : X → ℝ)
    (h : ∀ y, |orientKernel K o x y| ≤ H x y)
    (hi : ∀ y, |G ((o,y,t)::A)| / 2 + |G (cubic o y t ++ A)| ≤ b y) :
    |toss u K o x t G A| ≤ |u| * ∑ y, H x y * b y := by
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul,abs_mul,← mul_assoc |u|,mul_comm |u|]
  have he := abs_sub (G ((o,y,t)::A) / 2) (G (cubic o y t ++ A))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hh := (abs_nonneg _).trans (h y)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h y) (abs_nonneg u))
    (he.trans (hi y)) (abs_nonneg _) (mul_nonneg hh (abs_nonneg u))

theorem Stage.odd_cost (h : Stage c π r u v) (hm : 1 ≤ m) (he : |e| = 1)
    (hu : Bounded v s r e m) (q : Bool) (hf : Good s S f) (hw : shade e W = -1)
    (K H : X → X → ℝ) (o : Bool) (x : X) (t : Bool)
    (hK : ∀ y, |orientKernel K o x y| ≤ H x y) :
    |toss u K o x t (read v q f W) []| ≤
      2000 * (|u| * ∑ y, H x y) * (m * r^W.length * vol S * r) := by
  have hr := h.pos
  have hv := vol_pos S
  have h0 := zero_le_one.trans hm
  refine (abs_toss K H o x t _ [] (fun _ => 2000*(m*r^W.length*vol S*r)) hK
    (fun y => ?_)).trans_eq (by rw [← Finset.sum_mul];ring)
  have h₁ := h.odd (A := [(o,y,t)]) hm he hu q hf hw (by simp)
  have h₂ := h.odd (A := cubic o y t ++ []) hm he hu q hf hw (by norm_num [cubic])
  norm_num [cubic] at h₁ h₂ ⊢
  linarith only [h₁,h₂,show 0 ≤ m*r^W.length*vol S*r by positivity]

end Gas.Hub

end Kondo
