module

public import Kondo.RevEnvelope
public import Kondo.RevNat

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

theorem exact_moment (hc : checked m) (hn : n ≤ m+1) (hv : n < N) :
    mom N n = digit n / (9:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mom_zero,digit,pair_zero]
  | one => rw [mom_one hv]; norm_num [digit,pair_succ,pair_zero]
  | more n ih ih' =>
    have ht := mom_rec hv
    rw [ih (by omega) (by omega),ih' (by omega) (by omega)] at ht
    rw [digit_step]
    exact from_step (checked_at hc (by omega : n < m)) ht

set_option maxRecDepth 4000 in
theorem check_160 : checked 160 := by decide +kernel

set_option maxRecDepth 4000 in
theorem start :
    1644 * 9^160 ≤ 157 * digit 160 * 1000 ∧ 158 * digit 160 * 1000 ≤ 1656 * 9^160 ∧
    157 * 9 * digit 160 ≤ 158 * digit 161 ∧ 159 * digit 161 ≤ 158 * 9 * digit 160 := by
  decide +kernel

theorem after (hn : 160 ≤ n) (hv : n < N) (hw : 161 < N) :
    1.644 ≤ (n-3:ℝ)*mom N n ∧ (n-2:ℝ)*mom N n ≤ 1.656 := by
  have hs : (1644:ℝ) * 9^160 ≤ 157 * digit 160 * 1000 ∧
      158 * (digit 160:ℝ) * 1000 ≤ 1656 * 9^160 ∧
      157 * 9 * (digit 160:ℝ) ≤ 158 * digit 161 ∧
      159 * (digit 161:ℝ) ≤ 158 * 9 * digit 160 := by exact_mod_cast start
  have h1 := exact_moment check_160 (by decide : 160 ≤ 160+1) (by omega : 160 < N)
  have h2 := exact_moment check_160 (by decide : 161 ≤ 160+1) hw
  generalize digit 160 = a at h1 hs
  generalize digit 161 = b at h2 hs
  obtain ⟨h3,h4,h5,h6⟩ := hs
  apply spread (by decide : 100 ≤ 160) hn hv
  · unfold sandwich
    rw [h1,h2]
    norm_num
    constructor <;> linarith only [h5,h6]
  · rw [h1]; norm_num; linarith only [h3]
  rw [h1]; norm_num; linarith only [h4]

end Reverse

end Kondo
