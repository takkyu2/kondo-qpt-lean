module

public import Kondo.CenterTail
public import Kondo.HubCut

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
  {D : Module.End ℝ (List (Field X) → ℝ)} {ε k M l b α β : ℝ}
  {G : List (Field X) → ℝ} {C : Field X → Field X → ℝ}
  {p : Routes X} {d : Tariff r} {h : Pack s}
  {U : Pack s → List (Field X) → ℝ} {z : X}

theorem Stage.rad_sq (k : Stage c π r u v) : r^2 ≤ 1 :=
  (pow_le_pow_left₀ k.pos.le k.r1 2).trans_eq (one_pow _)

def pointPay (hr : r^2 ≤ 1) : Tariff r :=
  ⟨16*r^2,16,16,0,by positivity,by linarith,by linarith,by norm_num,le_rfl⟩

def pairPay (hr : r^2 ≤ 1) (hb : 0 ≤ b) : Tariff r :=
  ⟨65536*b,65536*b,65536,0,by positivity,le_rfl,
    by linarith only [mul_le_mul_of_nonneg_right hr hb],by norm_num,le_rfl⟩

def triplePay (hr : r^2 ≤ 1) (hb : 0 ≤ b) : Tariff r :=
  ⟨2^30*b*r^2,2^30*b,2^30*b,2^30,by positivity,
    by linarith only [mul_le_mul_of_nonneg_right hr hb],by linarith,by positivity,by positivity⟩

theorem Stage.point (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 1 ≤ m) (he : |e| = 1) (hu : Bounded v s r e m)
    (hp : Reaches c p z) (a : Field X) (ha : a.2.1 = z) :
    Covered v s (lead a) (pointPay k.rad_sq) p e m := by
  have hm' := zero_le_one.trans hm
  refine k.solve hs hm he hp (lead_graded a) (show (0:ℝ) ≤ 12 by norm_num) _ ?_ ?_ ?_
  · intro h
    exact ((k.close hm he hu h).head a).mono (by norm_num) (by norm_num) (by linarith)
  · intro h
    have h0 := h.w_pos k.pos hm' e
    rw [lead_at,Tariff.base]
    by_cases hw : shade e h.tail = 1
    · rw [ite_eq_left hw]
      norm_num [Pack.val,part,hw,pointPay]
      positivity
    rw [ite_eq_right hw]
    exact ((k.close hm he hu h).bound [a]).trans (by simp [pointPay]; linarith)
  intro h o x t
  rw [defect_lead (show Skew (h.val v e) from val_skew h v e)]
  apply ((k.close hm he hu h).meter.smul _).mono (by norm_num) (by norm_num)
  intro A
  have hi := k.hit o x t a
  rw [ha] at hi
  simp only [Tariff.slope,pointPay,mul_zero,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_right hi (h.w_pos k.pos hm' e),
    mul_nonneg (k.H0 x z) (h.w_pos k.pos hm' e)]

end Gas.Hub

end Kondo
