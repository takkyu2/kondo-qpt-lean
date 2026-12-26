module

public import Kondo.HighLegs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

theorem split_int (hs : 0 < s) (hb : 1 ≤ b) (hbs : b*s = 1/2)
    (h0 : size (hi 0 e y)^2 ≤ 1/2) (hq : qPos s e y ≤ P/2) (hp : 0 ≤ P) :
    (∫ t in (0:ℝ)..b, size (damp e (hi 0 e y) t)) ≤ 0.708 + 0.14*log b + 0.335*P := by
  have hc := damp_cont e (hi 0 e y)
  have hint := hc.intervalIntegrable (μ := volume)
  have h1 : (∫ t in (0:ℝ)..1, size (damp e (hi 0 e y) t)) ≤ 0.708 := by
    refine (intervalIntegral.integral_mono_on zero_le_one (hint 0 1)
      (intervalIntegrable_const (c := (0.708:ℝ))) ?_).trans_eq ?_
    · intro t ht
      apply le_of_sq_le_sq _ (by norm_num)
      exact ((hi_short ht.1 y e).trans h0).trans (by norm_num)
    simp
  have h2 := int_young (by norm_num : (0:ℝ) < 0.14) hb _ hc
  have h3 := damp_time_slice hs hb hbs.le e y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 b)]
  linarith only [h1,h2,h3,hq,hp]

def bandCost (s b P m : ℝ) :=
  3/2*s*√P + m*(0.708 + 0.14*log b + 0.335*P)

theorem leg_cost (hs : 0 < s) (hb : 1 ≤ b) (hbs : b*s = 1/2) (hm : 0 ≤ m)
    (h0 : size (hi 0 e y)^2 ≤ 1/2) (hq : qRow s e y ≤ P) (hp : 0 ≤ P)
    (he : qPos s e y = qPos s (-e) y) :
    Flow.cost b 0 m e y ≤ bandCost s b P m := by
  have hh : qPos s e y ≤ P/2 := by linarith only [he,two_pos s e y,hq]
  have h1 := endpoint hs (sqrt_nonneg P) (hq.trans_eq (sq_sqrt hp).symm) he hbs
    (zero_le_one.trans hb)
  rw [Flow.cost,← add_assoc,bandCost]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left (split_int hs hb hbs h0 hh hp) hm)

theorem band_cost (h : FreeModes J U e) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : 0 < s) (hb : 1 ≤ b) (hbs : b*s = 1/2) (hm : 0 ≤ m) (x : V)
    (hq : qSq J x s ≤ P) :
    bandLoss U e b 0 m x ≤ bandCost s b P m := by
  have h0 : 0 ≤ P := le_trans (show 0 ≤ qSq J x s from
    sum_nonneg (fun _ _ => sq_nonneg _)) hq
  have he := pos_equal h hp s x
  have hu := hi_size h hp x
  rw [← qRow_eq h hj hs] at hq
  exact max_le (leg_cost hs hb hbs hm hu.1 hq h0 he)
    (leg_cost hs hb hbs hm hu.2 (by rw [qRow_neg]; exact hq) h0 (by rw [neg_neg,he]))

end DOS

end Kondo
