module

public import Kondo.CenterPair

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

theorem empty_triple {I : Type} (C : I → I → ℝ) (G : List I → ℝ) (i j w : I)
    (a : ℝ) (hij : C i j = 0) (hiw : C i w = 0) :
    triple i j w a G [] = densityOp j w a (root C i G) [] := by
  simp [triple_at,densityOp_at,root_at,cut_cons,hij,hiw]

theorem Stage.triple_init (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 1 ≤ m) (he : |e| = 1)
    (hb : r^2 ≤ b) (hret : c.j * (∑ y, c.H z y*p.single y) ≤ 3*b)
    (hi : i.2.1 = z) (hij : kernel (F-L) i j = 0) (hiw : kernel (F-L) i w = 0)
    (hc : Covered v s (densityOp j w a) (pairPay k.rad_sq ((sq_nonneg _).trans hb)) p e m)
    (h : Pack s) :
    |triple i j w a (h.val v e) []| ≤ h.w r e m *
      (triplePay k.rad_sq ((sq_nonneg _).trans hb)).base e h.tail := by
  have hm' := zero_le_one.trans hm
  have hw := h.w_pos k.pos hm' e
  have hb' := (sq_nonneg _).trans hb
  by_cases ht : shade e h.tail = 1
  · norm_num [Tariff.base,triple_at,Pack.val,part,ht,triplePay]
    positivity
  have hh := k.end_cost hs hm' he (densityOp_graded j w a) hc rfl hret h i.1 i.2.2
  simp only [Tariff.base,pairPay,ite_self] at hh
  rw [← hi] at hh
  rw [empty_triple _ _ _ _ _ _ hij hiw]
  simp only [Tariff.base,triplePay,ite_eq_right ht]
  exact hh.trans (by linarith only [mul_nonneg hw hb'])

end Gas.Hub

end Kondo
