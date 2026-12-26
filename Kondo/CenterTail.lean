module

public import Kondo.CenterSolve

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

def Covered (v : View J F L) (s : Spins π) (D : Module.End ℝ (List (Field X) → ℝ))
    (d : Tariff r) (p : Routes X) (e m : ℝ) : Prop :=
  ∀ h : Pack s, Noise.Meter (kernel (F-L)) 4 8
    (fun A => h.w r e m*d.atWord p e h.tail A) (D (h.val v e))

theorem Covered.tracks (hc : Covered v s D d p e m) :
    Tracks (kernel (F-L)) (D ∘ value s v e) d p e m 0 := by
  intro h
  simp only [zero_add]
  exact hc h

theorem Covered.empty (hc : Covered v s D d p e m) (h : Pack s) :
    |D (value s v e h) []| ≤ h.w r e m*d.base e h.tail := by
  simpa only [value,List.length_nil,pow_zero,mul_one,Tariff.empty] using (hc h).bound []

theorem SmallRows.return_cost (hs : SmallRows c u)
    (d : Tariff r) (h₂ : d.two = 0) (e : ℝ) (W : List (Field X))
    (hret : c.j * (∑ y, c.H z y*p.single y) ≤ 3*b) :
    300*c.j*(∑ y, c.H z y*(0+d.atWord p e W []+d.bump p [] y)) ≤
      d.base e W + 2700*d.one*b := by
  have hh : 0 ≤ d.base e W := (d.empty p e W) ▸ d.nn p e W []
  have hx : (∑ y, c.H z y*(0+d.atWord p e W []+d.bump p [] y)) =
      (∑ y, c.H z y)*d.base e W + 3*d.one*(∑ y, c.H z y*p.single y) := by
    rw [Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp [Tariff.bump,Tariff.gain,Tariff.slope,h₂]
    ring
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_left hret d.o0,
    mul_le_mul_of_nonneg_right (hs.row z) hh,hh]

theorem Stage.end_cost (k : Stage c π r u v) (hs : SmallRows c u)
    (hm : 0 ≤ m) (he : |e| = 1) (hd : Graded ε D)
    (hc : Covered v s D d p e m) (h₂ : d.two = 0)
    (hret : c.j * (∑ y, c.H z y*p.single y) ≤ 3*b)
    (h : Pack s) (o t : Bool) :
    |D (root (kernel (F-L)) (o,z,t) (h.val v e)) []| ≤
      h.w r e m * (2*d.base e h.tail + 2700*d.one*b) := by
  have hl := d.push p h k.pos k.r1 hm (le_refl (0:ℝ)) e [] (o,z,t)
  simp only [zero_add,Tariff.empty] at hl
  have ha := (k.scatter hs hm le_rfl hc.tracks h o z t).bound []
  rw [List.length_nil,pow_zero,mul_one] at ha
  have hh := ha.trans (mul_le_mul_of_nonneg_left (hs.return_cost d h₂ e h.tail hret)
    (h.w_pos k.pos hm e))
  change |D (root _ _ (value s v e h)) []| ≤ _
  rw [k.law.scatter,map_add,map_smul,hd.scatter _ _ _ _ (fun j => val_skew j v e)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,shade_abs he,hd.sign,one_mul,one_mul]
  exact (add_le_add ((hc.empty _).trans hl) hh).trans_eq (by ring)

end Gas.Hub

end Kondo
