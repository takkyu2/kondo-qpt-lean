module

public import Kondo.ModeFlip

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

def posWeight (s v : ℝ) := if 0 < v then (s^2+v^2)⁻¹ else 0

def qPos (s : ℝ) (e y : V → ℝ) := ∑ k, posWeight s (e k)*y k^2

theorem pos_pair (s v : ℝ) :
    posWeight s v + posWeight s (-v) ≤ (s^2+v^2)⁻¹ := by
  rcases lt_trichotomy v 0 with h|h|h
  · simp [posWeight,h.not_gt,h]
  · simp only [posWeight,h,neg_zero,lt_self_iff_false,↓reduceIte]
    simp only [zero_add]
    positivity
  simp [posWeight,h,h.not_gt]

theorem two_pos (s : ℝ) (e y : V → ℝ) :
    qPos s e y + qPos s (-e) y ≤ qRow s e y := by
  rw [qPos,qPos,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [Pi.neg_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (pos_pair s (e k)) (sq_nonneg _)

theorem half_pos_row (h : FreeModes J U e) (hp : bipartite J η) (s : ℝ) (x : V) :
    qPos s e (U x) ≤ qRow s e (U x) / 2 ∧
    qPos s (-e) (U x) ≤ qRow s (-e) (U x) / 2 := by
  let E : Levels (oneBody J) := ⟨U,e,h.1,h.2.1,h.2.2⟩
  have he : qPos s e (U x) = qPos s (-e) (U x) := mode_reflect E hp (posWeight s) x
  rw [qRow_neg]
  constructor <;> linarith only [he,two_pos s e (U x)]

theorem damp_qPos (hs : 0 < s) (ht : 0 ≤ t) (hb : t*s ≤ 1) :
    (t * size (damp e (hi 0 e y) t))^2 ≤ qPos s e y := by
  rw [mul_pow,size_sq,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [damp,hi,posWeight]
  split
  · rename_i h
    rw [mul_pow,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (exp_pole hs ht h hb) (sq_nonneg _)
  simp

theorem hi_short (ht : 0 ≤ t) (y : V → ℝ) (e : V → ℝ) :
    size (damp e (hi 0 e y) t)^2 ≤ size (hi 0 e y)^2 := by
  rw [size_sq,size_sq]
  refine sum_le_sum fun i _ => ?_
  rw [damp,mul_pow,hi]
  split
  · rename_i h
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith)))
  simp

end DOS

end Kondo
