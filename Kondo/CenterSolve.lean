module

public import Kondo.CenterBudget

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

theorem Stage.step (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 0 ≤ m) (he : |e| = 1) (hp : Reaches c p z) (hd : Graded ε D)
    (hM : 0 ≤ M) (hu : Tracks (kernel (F-L)) (D ∘ value s v e) d p e m M)
    (h : Pack s) (o : Bool) (x : X) (t : Bool)
    (hb : Noise.Meter (kernel (F-L)) 4 8 (fun A => h.w r e m * (c.H x z*d.slope p A))
      (defect (kernel (F-L)) ε D (o,x,t) (h.val v e))) :
    Noise.Meter (kernel (F-L)) 4 8
      (fun A => h.w r e m * (M/2 + d.atWord p e h.tail ((o,x,t)::A))*8)
      (remainder (kernel (F-L)) (D (h.val v e)) (o,x,t)) := by
  have hw := (hu (h.push (o,x,t))).smul (-shade e h.tail)
  have ha := (k.scatter hs hm hM hu h o x t).smul ε
  have H := (hb.add hw).add ha
  change Noise.Meter _ _ _ _ (defect _ ε D _ (value s v e h) + _ + _) at H
  rw [← k.law.split e h o x t hd] at H
  have hh := H.smul ε
  simp only [smul_smul,hd.twice,one_smul,hd.sign,abs_neg,shade_abs he,one_mul] at hh
  refine hh.mono (by norm_num) (by norm_num) (fun A => ?_)
  linarith only [d.push p h k.pos k.r1 hm hM e A (o,x,t),
    mul_le_mul_of_nonneg_left (hp.total k.toStable hs d h.tail A x o t e hM)
      (h.w_pos k.pos hm e)]

theorem Stage.solve (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 1 ≤ m) (he : |e| = 1) (hp : Reaches c p z) (hd : Graded ε D)
    (hl : 0 ≤ l) (d : Tariff r)
    (wide : ∀ h : Pack s, Noise.Test (kernel (F-L)) 4 8 (l*h.w r e m) (D (h.val v e)))
    (h0 : ∀ h : Pack s, |D (h.val v e) []| ≤ h.w r e m * d.base e h.tail)
    (hb : ∀ (h : Pack s) (o : Bool) (x : X) (t : Bool),
      Noise.Meter (kernel (F-L)) 4 8 (fun A => h.w r e m * (c.H x z*d.slope p A))
        (defect (kernel (F-L)) ε D (o,x,t) (h.val v e))) :
    ∀ h : Pack s, Noise.Meter (kernel (F-L)) 4 8
      (fun A => h.w r e m*d.atWord p e h.tail A) (D (h.val v e)) := by
  have hm' := zero_le_one.trans hm
  refine k.noisy.cost (pairing_skew _) (fun h => hd.skew (val_skew h v e))
    (by norm_num) (by norm_num) (fun h => h.w_pos k.pos hm' e)
    (fun h => d.charge p e h.tail) (fun h => d.nn p e h.tail []) wide hl ?_ ?_
  · simpa only [Tariff.empty] using h0
  rintro M hM hu h ⟨o,x,t⟩
  exact k.step hs hm' he hp hd hM hu h o x t (hb h o x t)

end Gas.Hub

end Kondo
