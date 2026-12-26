module

public import Kondo.DampInt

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

theorem pos_equal (h : FreeModes J U e) (hp : bipartite J η) (s : ℝ) (x : V) :
    qPos s e (U x) = qPos s (-e) (U x) := by
  let E : Levels (oneBody J) := ⟨U,e,h.1,h.2.1,h.2.2⟩
  exact mode_reflect E hp (posWeight s) x

theorem cold_split (hs : 0 < s) (e y : V → ℝ) :
    4 * size (band e y - hi 0 e y)^2 + s^2 * (qPos s e y + qPos s (-e) y) =
      s^2 * qRow s e y := by
  rw [size_sq,qPos,qPos,qRow,← sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply,Pi.neg_apply,band,hi,posWeight,fermi,↓reduceIte,
    neg_lt_zero,neg_eq_zero,neg_sq]
  rcases lt_trichotomy (e k) 0 with h|h|h
  · simp [h,h.not_gt,h.ne]
  · simp [h]
    field_simp
    ring
  simp [h,h.not_gt]

theorem endpoint (hs : 0 < s) (hp : 0 ≤ P) (hq : qRow s e y ≤ P^2)
    (he : qPos s e y = qPos s (-e) y) (hb : b*s = 1/2) (hb' : 0 ≤ b) :
    size (band e y - hi 0 e y) + size (damp e (hi 0 e y) b) ≤ 3/2*s*P := by
  have ht := damp_qPos (e := e) (y := y) hs hb' (by linarith)
  have h1 := mul_le_mul_of_nonneg_left ht (sq_nonneg s)
  rw [mul_pow b,← mul_assoc,← mul_pow,mul_comm s b,hb] at h1
  have h2 := cold_split hs e y
  rw [← he] at h2
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hq (sq_nonneg s),
    sq_nonneg (8*size (band e y - hi 0 e y)-size (damp e (hi 0 e y) b))]

theorem hi_size (h : FreeModes J U e) (hp : bipartite J η) (x : V) :
    size (hi 0 e (U x))^2 ≤ 1/2 ∧ size (hi 0 (-e) (U x))^2 ≤ 1/2 := by
  let E : Levels (oneBody J) := ⟨U,e,h.1,h.2.1,h.2.2⟩
  have he : size (hi 0 e (U x))^2 = size (hi 0 (-e) (U x))^2 := by
    rw [size_sq,size_sq]
    have hf := mode_reflect E hp (fun x => if 0 < x then 1 else 0) x
    simpa only [E,ite_mul,one_mul,zero_mul,hi,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      Pi.neg_apply] using hf
  have h1 : size (hi 0 e (U x))^2 + size (hi 0 (-e) (U x))^2 ≤ size (U x)^2 := by
    rw [size_sq,size_sq,size_sq,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rcases lt_trichotomy (e i) 0 with h|h|h
    · simp [hi,h,h.not_gt]
    · simp [hi,h,sq_nonneg]
    simp [hi,h,h.not_gt]
  rw [bare_row h.2.1] at h1
  constructor <;> linarith

end DOS

end Kondo
