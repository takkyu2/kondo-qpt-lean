module

public import Kondo.CenterStart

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
  {i j w : Field X}

theorem Stage.leg (k : Stage c π r u v) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hc : Covered v s D (pairPay k.rad_sq hb) p e m) (h : Pack s)
    (hw : |a| ≤ c.H x z) :
    Noise.Meter (kernel (F-L)) 4 8
      (fun A => h.w r e m*c.H x z*(65536*(b+p.sum A))) (a • D (h.val v e)) := by
  apply ((hc h).smul a).mono (by norm_num) (by norm_num)
  intro A
  have hi := mul_le_mul_of_nonneg_right hw
    (mul_nonneg (h.w_pos k.pos hm e) (add_nonneg hb (p.nonneg A).1))
  simp only [Tariff.atWord,Tariff.base,pairPay,ite_self,zero_mul,add_zero]
  linarith only [hi]

theorem Stage.center_three (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 1 ≤ m) (he : |e| = 1) (hu : Bounded v s r e m)
    (hp : Reaches c p z) (hb : r^2 ≤ b) (hret : c.j * (∑ y, c.H z y*p.single y) ≤ 3*b)
    (hi : i.2.1 = z) (hj : j.2.1 = z) (hw : w.2.1 = z)
    (hij : kernel (F-L) i j = 0) (hiw : kernel (F-L) i w = 0)
    (ha : |a| ≤ 1) (hjw : |kernel (F-L) j w - a| ≤ r^2) :
    Covered v s (triple i j w a) (triplePay k.rad_sq ((sq_nonneg _).trans hb)) p e m := by
  have hm' := zero_le_one.trans hm
  have hb' := (sq_nonneg _).trans hb
  have h₁ := k.center_pair hs hm he hu hp hb hret j w hj hw ha hjw
  refine k.solve hs hm he hp (triple_graded i j w a) (show (0:ℝ) ≤ 1740 by norm_num) _
    (fun h => triple_test (k.close hm he hu h) (h.w_pos k.pos hm' e) i j w ha)
    (k.triple_init hs hm he hb hret hi hij hiw h₁) ?_
  intro h o x t
  have h₂ := k.center_pair hs hm he hu hp hb hret i w hi hw
    (show |(0:ℝ)| ≤ 1 by norm_num) (by rw [hiw,sub_zero,abs_zero];exact sq_nonneg _)
  have h₃ := k.center_pair hs hm he hu hp hb hret i j hi hj
    (show |(0:ℝ)| ≤ 1 by norm_num) (by rw [hij,sub_zero,abs_zero];exact sq_nonneg _)
  have hh (y : Field X) (hy : y.2.1 = z) : |kernel (F-L) (o,x,t) y| ≤ c.H x z := by
    rw [← hy]
    exact k.hit _ _ _ _
  rw [defect_triple (show Skew (h.val v e) from val_skew h v e)]
  have H := (k.leg hm' hb' h₁ h (hh i hi)).sub
    ((k.leg hm' hb' h₂ h (hh j hj)).sub (k.leg hm' hb' h₃ h (hh w hw)))
  apply H.mono (by norm_num) (by norm_num)
  intro A
  have hq := mul_nonneg (h.w_pos k.pos hm' e) (k.H0 x z)
  simp only [Tariff.slope,triplePay]
  linarith only [mul_nonneg hq hb',mul_nonneg hq (p.nonneg A).1]

end Gas.Hub

end Kondo
