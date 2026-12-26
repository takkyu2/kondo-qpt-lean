module

public import Kondo.RevDelta
public import Kondo.RevAdjacent
public import Kondo.RevMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

variable {L : ℕ}

theorem base_shrink (hs : 0 < s) (hm : 1 ≤ m) : base s^m ≤ 9/s^2 := by
  refine (pow_le_pow_of_le_one (base_pos _).le (base_max s) hm).trans ?_
  rw [pow_one,base]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem edge_cost {a b c : ℝ} (ha : 0 ≤ a) (hb : 9*a ≤ b)
    (ht : b ≤ 1) (hc : b ≤ 9*a+9*c) :
    9*a^2 ≤ (b/3)^2 ∧ (b/3)^2 ≤ 9*a^2+2*c := by
  constructor
  · nlinarith only [sq_nonneg (b-9*a),mul_nonneg ha (sub_nonneg.mpr hb)]
  have he := mul_le_mul_of_nonneg_right (add_le_add (hb.trans ht) ht)
    (sub_nonneg.mpr hb)
  linarith only [he,hc]

theorem adjacent_poly (x : Honey L) (a : Fin 3) (hm : 1 ≤ m) (hs : 0 < s) :
    series (delta (L+3)) shift m s ≤ pole x (honeyStep x a) s ∧
    pole x (honeyStep x a) s ≤ series (delta (L+3)) shift (2*m) s + 2*mom (L+3) m/s^2 := by
  have ht := refined (N := L+3) hs m
  rw [← (DOS.honey_modes x).q honey_symm hs] at ht
  have hp := (q_partial x m hs).1
  have hh := link_id (L+3) m s
  have hl : 9*link (L+3) m s ≤ 1-s^2*qSq (honeyJ L) x s := by linarith only [hh,ht]
  have hn : 0 ≤ qSq (honeyJ L) x s := sum_nonneg fun _ _ => sq_nonneg _
  have hu : 1-s^2*qSq (honeyJ L) x s ≤ 9*link (L+3) m s + 9*(mom (L+3) m/s^2) := by
    have he := mul_le_mul_of_nonneg_left (base_shrink hs hm) (mom_nn (L+3) m)
    rw [← mul_div_assoc,mul_comm _ (9:ℝ),mul_div_assoc] at he
    linarith only [hh,he,mul_le_mul_of_nonneg_left hp (sq_nonneg s)]
  obtain ⟨h1,h2⟩ := edge_cost (link_nn _ _ _) hl (by nlinarith [mul_nonneg (sq_nonneg s) hn]) hu
  have he := squeeze (delta (L+3)) shift m (delta_nn _) (by norm_num : (0:ℝ) ≤ 9)
    (s := s) (fun i j => w_odd i j s)
  rw [pole,← show (1-s^2*qSq (honeyJ L) x s)/3 = ‖freeR (honeyJ L) s (honeyStep x a) x‖
    by linarith only [adjacent_norm x a hs],mul_div_assoc]
  exact ⟨he.1.trans h1,h2.trans (add_le_add_left he.2 _)⟩

end Reverse

end Kondo
