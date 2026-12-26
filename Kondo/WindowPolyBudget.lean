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
theorem polyBudget0 (ha : -1 ≤ x) (hb : x ≤ -3/4) :
    0 < budget x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : budget x =
      19504/625 * (x - (-1))^0 * ((-3/4) - x)^4 +
      48248/625 * (x - (-1))^1 * ((-3/4) - x)^3 +
      41522/625 * (x - (-1))^2 * ((-3/4) - x)^2 +
      57861/2500 * (x - (-1))^3 * ((-3/4) - x)^1 +
      7079/2500 * (x - (-1))^4 * ((-3/4) - x)^0 := by
    unfold budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyBudget1 (ha : -3/4 ≤ x) (hb : x ≤ -5/8) :
    0 < budget x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : budget x =
      28316/625 * (x - (-3/4))^0 * ((-5/8) - x)^4 +
      54174/625 * (x - (-3/4))^1 * ((-5/8) - x)^3 +
      5521/125 * (x - (-3/4))^2 * ((-5/8) - x)^2 +
      5821/1250 * (x - (-3/4))^3 * ((-5/8) - x)^1 +
      1246/625 * (x - (-3/4))^4 * ((-5/8) - x)^0 := by
    unfold budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyBudget2 (ha : -5/8 ≤ x) (hb : x ≤ -1/2) :
    0 < budget x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : budget x =
      1246/625 * (x - (-5/8))^0 * ((-1/2) - x)^4 +
      2823/250 * (x - (-5/8))^1 * ((-1/2) - x)^3 +
      40046/625 * (x - (-5/8))^2 * ((-1/2) - x)^2 +
      61192/625 * (x - (-5/8))^3 * ((-1/2) - x)^1 +
      5408/125 * (x - (-5/8))^4 * ((-1/2) - x)^0 := by
    unfold budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyBudget3 (ha : -1/2 ≤ x) (hb : x ≤ 0) :
    0 < budget x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : budget x =
      169/1000 * (x - (-1/2))^0 * ((0) - x)^4 +
      9251/5000 * (x - (-1/2))^1 * ((0) - x)^3 +
      16019/2500 * (x - (-1/2))^2 * ((0) - x)^2 +
      1747/250 * (x - (-1/2))^3 * ((0) - x)^1 +
      1496/625 * (x - (-1/2))^4 * ((0) - x)^0 := by
    unfold budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

set_option maxHeartbeats 1200000 in
theorem polyBudget4 (ha : 0 ≤ x) (hb : x ≤ 1) :
    0 < budget x := by
  have h₁ := sub_nonneg.mpr ha
  have h₂ := sub_nonneg.mpr hb
  have he : budget x =
      187/1250 * (x - (0))^0 * ((1) - x)^4 +
      9217/10000 * (x - (0))^1 * ((1) - x)^3 +
      4547/2500 * (x - (0))^2 * ((1) - x)^2 +
      6293/5000 * (x - (0))^3 * ((1) - x)^1 +
      3439/10000 * (x - (0))^4 * ((1) - x)^0 := by
    unfold budget regular
    ring
  rw [he]
  rcases ha.eq_or_lt with he|he
  · rw [← he]
    norm_num
  have h₃ := sub_pos.mpr he
  positivity

end Window

end Kondo
