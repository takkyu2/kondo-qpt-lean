module

public import Kondo.CeilRates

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

theorem Stable.HK (h : Stable c π r) (x y : X) : c.H x y ≤ c.K x y := by
  have h0 : 0 ≤ ∑ z, c.H x z * c.K z y :=
    sum_nonneg fun z _ => mul_nonneg (h.H0 _ _) (h.K0 _ _)
  have := h.jp
  exact (le_add_of_nonneg_right (by positivity)).trans (h.chain x y)

theorem Stable.toll_le (h : Stable c π r) (B : Finset V) (i : V) :
    c.δ ≤ toll c B i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => h.D0 _ _)

theorem Stable.toll_pos (h : Stable c π r) (B : Finset V) (i : V) :
    0 < toll c B i := h.δp.trans_le (h.toll_le _ _)

theorem Stable.hit (h : Stable c π r) (hi : i ∈ B) : 1 ≤ toll c B i :=
  (h.self i).trans ((single_le_sum (f := c.D i) (fun j _ => h.D0 i j) hi).trans
    (le_add_of_nonneg_left h.δp.le))

theorem Stable.price_nonneg (h : Stable c π r) (B R : Finset V) : 0 ≤ price c B R :=
  sum_nonneg fun _ _ => (h.toll_pos _ _).le

theorem Stable.price_mem (h : Stable c π r) (B : Finset V) (hi : i ∈ R) :
    toll c B i ≤ price c B R :=
  single_le_sum (f := toll c B) (fun _ _ => (h.toll_pos _ _).le) hi

theorem Stable.price_insert (h : Stable c π r) (i : V) (B R : Finset V) :
    price c B (insert i R) ≤ price c B R + toll c B i := by
  by_cases hi : i ∈ R
  · rw [insert_eq_of_mem hi]
    exact le_add_of_nonneg_right (h.toll_pos _ _).le
  rw [price,sum_insert hi,add_comm]; exact le_rfl

theorem Stable.toll_insert (h : Stable c π r) (i j : V) (B : Finset V) :
    toll c (insert j B) i ≤ toll c B i + c.D i j := by
  by_cases hj : j ∈ B
  · rw [insert_eq_of_mem hj]
    exact le_add_of_nonneg_right (h.D0 _ _)
  rw [toll,sum_insert hj,toll]
  exact le_of_eq (by ring)

theorem Stable.path_nn (h : Stable c π r) (ht : ∀ i, 0 ≤ t i) (x y : X) :
    0 ≤ path π c.K c.K t x y :=
  sum_nonneg fun _ _ => mul_nonneg (h.K0 _ _) (mul_nonneg (ht _) (h.K0 _ _))

end Gas

end Kondo
