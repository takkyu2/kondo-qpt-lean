module

public import Kondo.WindowResidue
public import Kondo.CubicBox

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

def target (d a : ℝ) (k : Cube m) := 1+2.1*p d k-3.1*low screen d a k

theorem linear_power (hx : |x| ≤ 1) (n : ℕ) :
    1-x^n ≤ (n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : x^n ≤ 1 := le_of_abs_le (by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hx)
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_of_le_one_left (sub_nonneg.mpr (le_of_abs_le hx)) hu]

theorem shortfall (h : Size m d) (ha : a ≤ 1/1400) (k : Cube m) :
    1-L d a k ≤ 1-p d k ∧ |L d a k| ≤ 1 := by
  have hd : a/8 ≤ kernel m d 0 := by linarith only [ha,h.diagonal.1]
  have he : off m d ≤ strength m d a := by
    unfold strength CWalk.off
    linarith only [hd]
  have hs := (off_pos h).trans_le he
  obtain ⟨w,hw,hh⟩ := L_prob h.pos hd hs
  constructor
  · rw [L,sub_le_sub_iff_left,le_div_iff₀ hs]
    have hk := p_energy h k
    unfold energy at hk
    have hn := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (le_of_abs_le (p_one h k)))
    unfold strength Cubic.total at *
    linarith only [hk,hn]
  rw [hh]
  exact hw.bound _

theorem target_le (d a : ℝ) (k : Cube m) : target d a k ≤ 1+2.1*p d k := by
  have hh := (walk_bound k).1
  unfold target low screen
  exact sub_le_self _ (by positivity)

theorem target_gap (h : Size m d) (ha : a ≤ 1/1400) (k : Cube m) :
    target d a k ≤ 240000000000 * (1-p d k) := by
  have hv := gap h k
  have hw := walk_bound k
  have hh : 1-screen k ≤ 40000000000 * (1-walk k) := by
    have hm := linear_power (by rw [abs_of_nonneg hw.1]; exact hw.2 : |walk k| ≤ 1) Cubic.length
    rw [show (Cubic.length:ℝ) = 40000000000 by norm_num [Cubic.length]] at hm
    exact hm
  have he := shortfall h ha k
  have h₂ := linear_power he.2 2
  have hu : L d a k ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) he.2
  have ht : screen k ≤ 1 := pow_le_one₀ hw.1 hw.2
  unfold target low
  push_cast at h₂
  linarith only [hv,walk_gap k,hh,he.1,h₂,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht),
    le_of_abs_le (p_one h k)]

end Window

end Kondo
