module

public import Kondo.WindowWeights

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

set_option maxHeartbeats 1200000 in
theorem polyScale0 (ha : -1 ≤ x) (hb : x ≤ -3/4) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      75072/125 * (x - (-1))^0 * ((-3/4) - x)^4 +
      149544/125 * (x - (-1))^1 * ((-3/4) - x)^3 +
      90432/125 * (x - (-1))^2 * ((-3/4) - x)^2 +
      31107/250 * (x - (-1))^3 * ((-3/4) - x)^1 +
      3339/500 * (x - (-1))^4 * ((-3/4) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale1 (ha : -3/4 ≤ x) (hb : x ≤ -23/32) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      3419136/125 * (x - (-3/4))^0 * ((-23/32) - x)^4 +
      1484544/25 * (x - (-3/4))^1 * ((-23/32) - x)^3 +
      4875264/125 * (x - (-3/4))^2 * ((-23/32) - x)^2 +
      42516/5 * (x - (-3/4))^3 * ((-23/32) - x)^1 +
      153969/100 * (x - (-3/4))^4 * ((-23/32) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale2 (ha : -23/32 ≤ x) (hb : x ≤ -11/16) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      153969/100 * (x - (-23/32))^0 * ((-11/16) - x)^4 +
      95358/25 * (x - (-23/32))^1 * ((-11/16) - x)^3 +
      3116934/125 * (x - (-23/32))^2 * ((-11/16) - x)^2 +
      5482296/125 * (x - (-23/32))^3 * ((-11/16) - x)^1 +
      2650932/125 * (x - (-23/32))^4 * ((-11/16) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale3 (ha : -11/16 ≤ x) (hb : x ≤ -5/8) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      662733/500 * (x - (-11/16))^0 * ((-5/8) - x)^4 +
      1302912/125 * (x - (-11/16))^1 * ((-5/8) - x)^3 +
      3558546/125 * (x - (-11/16))^2 * ((-5/8) - x)^2 +
      3828048/125 * (x - (-11/16))^3 * ((-5/8) - x)^1 +
      1407972/125 * (x - (-11/16))^4 * ((-5/8) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale4 (ha : -5/8 ≤ x) (hb : x ≤ -1/2) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      351993/500 * (x - (-5/8))^0 * ((-1/2) - x)^4 +
      577473/125 * (x - (-5/8))^1 * ((-1/2) - x)^3 +
      1334988/125 * (x - (-5/8))^2 * ((-1/2) - x)^2 +
      1270512/125 * (x - (-5/8))^3 * ((-1/2) - x)^1 +
      85248/25 * (x - (-5/8))^4 * ((-1/2) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale5 (ha : -1/2 ≤ x) (hb : x ≤ 0) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      333/25 * (x - (-1/2))^0 * ((0) - x)^4 +
      53793/500 * (x - (-1/2))^1 * ((0) - x)^3 +
      70821/250 * (x - (-1/2))^2 * ((0) - x)^2 +
      33618/125 * (x - (-1/2))^3 * ((0) - x)^1 +
      11232/125 * (x - (-1/2))^4 * ((0) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyScale6 (ha : 0 ≤ x) (hb : x ≤ 1) :
    0 < scale x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : scale x =
      702/125 * (x - (0))^0 * ((1) - x)^4 +
      16887/500 * (x - (0))^1 * ((1) - x)^3 +
      71523/1000 * (x - (0))^2 * ((1) - x)^2 +
      2799/40 * (x - (0))^3 * ((1) - x)^1 +
      1827/50 * (x - (0))^4 * ((1) - x)^0 := by
    unfold scale
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

end Window

end Kondo
