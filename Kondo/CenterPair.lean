module

public import Kondo.CenterPoint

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

theorem empty_densityOp {I : Type} (C : I → I → ℝ) (G : List I → ℝ) (x y : I) (a : ℝ) :
    densityOp x y a G [] =
      lead y (root C x G) [] + (C x y-a)*G [] := by
  rw [densityOp_at,lead_at,root_at,cut_cons,cut_nil,smul_eq_mul]
  ring

/-- No sum of absolute values of the density and its counterterm is taken here. -/
theorem Stage.center_pair (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 1 ≤ m) (he : |e| = 1) (hu : Bounded v s r e m)
    (hp : Reaches c p z) (hb : r^2 ≤ b) (hret : c.j * (∑ y, c.H z y*p.single y) ≤ 3*b)
    (x y : Field X) (hx : x.2.1 = z) (hy : y.2.1 = z) (ha : |a| ≤ 1)
    (hxy : |kernel (F-L) x y - a| ≤ r^2) :
    Covered v s (densityOp x y a) (pairPay k.rad_sq ((sq_nonneg _).trans hb)) p e m := by
  have hm' := zero_le_one.trans hm
  have hb' := (sq_nonneg _).trans hb
  refine k.solve hs hm he hp (densityOp_graded x y a) (show (0:ℝ) ≤ 145 by norm_num) _
    (fun h => densityOp_test (k.close hm he hu h) (h.w_pos k.pos hm' e) x y ha) ?_ ?_
  · intro h
    have hw := h.w_pos k.pos hm' e
    simp only [Tariff.base,pairPay,ite_self]
    by_cases ht : shade e h.tail = 1
    · have hh := k.end_cost hs hm' he (lead_graded y)
        (k.point hs hm he hu hp y hy) rfl hret h x.1 x.2.2
      simp only [Tariff.base,pointPay,ite_eq_left ht] at hh
      rw [← hx] at hh
      rw [empty_densityOp (kernel (F-L))]
      refine (abs_add_le _ _).trans ((add_le_add hh (show _ ≤ r^2*h.w r e m from ?_)).trans ?_)
      · rw [abs_mul]
        exact mul_le_mul hxy (h.empty k.pos hm' he hu) (abs_nonneg _) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hb hw,mul_nonneg hw hb']
    norm_num [densityOp_at,Pack.val,part,Ne.symm ht]
    positivity
  intro h o w t
  have hw := h.w_pos k.pos hm' e
  have hg := (k.close hm he hu h).meter
  rw [defect_densityOp (show Skew (h.val v e) from val_skew h v e)]
  refine (((hg.head y).smul _).sub ((hg.head x).smul _)).mono
    (by norm_num) (by norm_num) (fun A => ?_)
  have h₁ := k.hit o w t x
  have h₂ := k.hit o w t y
  rw [hx] at h₁
  rw [hy] at h₂
  simp only [Tariff.slope,pairPay,mul_zero,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_right h₁ hw,mul_le_mul_of_nonneg_right h₂ hw,
    mul_nonneg (k.H0 w z) hw]

end Gas.Hub

end Kondo
