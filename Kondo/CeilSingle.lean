module

public import Kondo.CeilToll
public import Kondo.CeilScalar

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

def Charges (π : X → V) (P : Finset V → Obs X → ℝ → Prop) (t : V → ℝ) :=
  ∀ {S f T}, P S f T → ∀ y (u : Dir), P (insert (π y) S)
    (addAt y (some u) f) (T+t (π y))

theorem Stable.source_cost (h : Stable c π r)
    (x : X) (ha : 0 ≤ a) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hp : 24*c.j*(∑ y, c.H x y * t (π y)) ≤ d) :
    (∑ y, c.H x y * (3*c.j*(2*(4*a)*(T+t (π y)+d)))) ≤ a*(T+2*d) := by
  calc
    _ = a * (24*c.j*(∑ y, c.H x y) * (T+d) + 24*c.j*(∑ y, c.H x y * t (π y))) := by
      rw [mul_add a,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
        Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ a * (1/2 * (T+d) + d) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (h.row x) (by positivity)) hp) ha
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha

theorem Fits.single_bound (h : Fits c π r v)
    {P : Finset V → Obs X → ℝ → Prop} (q : Bool)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i)
    (hp : ∀ x, 24*c.j*(∑ y, c.H x y * t (π y)) ≤ d)
    (hs : Charges π P t)
    (hb : ∀ {S f T}, P S f T → ∀ o x b,
      |v.single q o x b f W - v.source (F-L) q o x b f W| ≤ a * vol S * T)
    (hf : P S f T) (hT : 0 ≤ T) (o : Bool) (x : X) (b : Bool) :
    |v.single q o x b f W| ≤ 2*(a * vol S)*(T+d) := by
  induction f using (measure (fun f : Obs X => (active f).card)).wf.induction
      generalizing x b S T with
  | _ f ih =>
    have hu := vol_pos S
    have hU : 0 ≤ a * vol S := by positivity
    have hr : |v.source (F-L) q o x b f W| ≤ a * vol S * (T+2*d) := by
      refine le_trans ?_ (h.source_cost x hU hT hd (hp x))
      refine abs_outer (h.high o x) fun y => abs_dir_sg (h.exchange y)
        (fun u => abs_twist o (axis u) b) (fun u => ?_)
      have hty := ht (π y)
      by_cases hz : addAt y (some u) f = 0
      · rw [hz,View.single_zero,abs_zero]; positivity
      refine (ih _ (active_add hz) (hs hf y u) (add_nonneg hT hty) y _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left (vol_insert (π y) S) ha]
    rw [← sub_add_cancel (v.single q o x b f W) (v.source (F-L) q o x b f W)]
    exact (abs_add_le _ _).trans ((add_le_add (hb hf o x b) hr).trans_eq (by ring))

end Gas

end Kondo
