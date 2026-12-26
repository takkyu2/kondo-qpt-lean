module

public import Kondo.TrailColumn
public import Kondo.TrailCloud

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Polymer

abbrev Pair (V : Type) [Fintype V] := Run V × Run V
abbrev Point (V : Type) [Fintype V] := Branch (Label V) (Run V)

def factor (J : V → V → ℝ) (a : ℝ) (i : V) (p : Pair V) :=
  (1/3:ℝ) * boost J a i p.1 * boost J a i p.2

def region (i : V) (p : Pair V) := extent i p.1 ∪ extent i p.2

def weight (J : V → V → ℝ) (a : ℝ) (x : Point V) := factor J a x.1.1 x.2

def rate (J : V → V → ℝ) (a : ℝ) (f : V → ℝ) (x : Point V) := |f x.1.1| * weight J a x

theorem factor_nn (J : V → V → ℝ) (ha : 0 ≤ a) (i : V) (p : Pair V) : 0 ≤ factor J a i p :=
  mul_nonneg (mul_nonneg (by norm_num) (boost_nn ha _ _ _)) (boost_nn ha _ _ _)

theorem weight_nn (J : V → V → ℝ) (ha : 0 ≤ a) (x : Point V) : 0 ≤ weight J a x :=
  factor_nn J ha _ _

theorem rate_nn (J : V → V → ℝ) (ha : 0 ≤ a) (f : V → ℝ) (x : Point V) : 0 ≤ rate J a f x :=
  mul_nonneg (abs_nonneg _) (weight_nn J ha _)

theorem two_sum {D : Type} [Fintype D] (B L : D → ℝ) (F : D × D → ℝ)
    (h : ∀ x y, F (x,y) ≤ (B x * L y + B y * L x)/3) :
    ∑ p, F p ≤ (2/3:ℝ) * (∑ x, B x) * ∑ y, L y := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [← sum_div,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem expense (m : Mild o J g u a) (i : V) :
    ∑ p, factor J a i p * (region i p).card ≤ 1 := by
  let L := fun d => boost J a i d * (extent i d).card
  refine (two_sum (boost J a i) L _ ?_).trans ?_
  · intro x y
    refine (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (card_union_le (extent i x) (extent i y)))
      (factor_nn J m.pos.le i (x,y))).trans_eq ?_
    rw [Nat.cast_add]
    unfold factor L
    dsimp only
    ring
  have hL : 0 ≤ ∑ d, L d :=
    sum_nonneg fun d _ => mul_nonneg (boost_nn m.pos.le _ _ _) (by positivity)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (boost_total m i) (by norm_num))
    (boost_size m i) hL (by norm_num)).trans (by norm_num)

theorem incidence (m : Mild o J g u a) (j i : V) :
    (∑ p, if j ∈ region i p then factor J a i p else 0) ≤
      (2/3:ℝ) * (15/14) * ∑ d, touch J a j i d := by
  refine (two_sum (boost J a i) (touch J a j i) _ ?_).trans ?_
  · intro x y
    have hx := boost_nn m.pos.le J i x
    have hy := boost_nn m.pos.le J i y
    have hp := mul_nonneg hx hy
    by_cases h1 : j ∈ extent i x <;> by_cases h2 : j ∈ extent i y <;>
      simp only [region,mem_union,h1,h2,or_false,or_true,↓reduceIte,
        factor,touch] <;> nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (boost_total m i) (by norm_num))
    (sum_nonneg fun d _ => touch_nn m.pos.le _ _ _ _)

end Growth

end Kondo
