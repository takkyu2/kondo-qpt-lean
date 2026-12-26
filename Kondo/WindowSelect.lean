module

public import Kondo.WindowTrial
public import Kondo.WindowCharge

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

theorem select (h : Size m d) (ha : a ≤ 1/1400) (k : Cube m) :
    ∃ f v : ℝ, f^2 ≤ stepSize*scale (p d k) ∧
      stepSize*target d a k ≤ (1-p d k)*(f*v-(f*v)^2/2)-0.0523*f^2 ∧
      (1-p d k)*v^2/2 ≤ stepSize*surcharge d k := by
  have hp := step_pos
  have hx := p_one h k
  rcases le_or_gt (target d a k) 0 with hy|hy
  · have hs := posScale (abs_le.mp hx).1 (abs_le.mp hx).2
    refine ⟨0,0,?_,?_,?_⟩
    · norm_num
      positivity
    · simpa using mul_nonpos_of_nonneg_of_nonpos hp.le hy
    · simpa using mul_nonneg hp.le (surge_nn h k)
  have hg := target_gap h ha k
  have hk : k ≠ 0 := by
    intro hk
    have he : p d k = 1 := hk.symm ▸ (hat_zero _).trans (P_ok h).2.2
    linarith only [he,hg,hy]
  have hu := p_lt h hk
  have hy' := target_le d a k
  obtain ⟨s,hs,hb,he,hc⟩ := field_grant hx hu hy hy'
  obtain ⟨hh,h₁,h₂⟩ := small_fee hx hu hy hy' hg hs hb hc
  obtain ⟨f,v,hf,hv,ht⟩ := trial hu hs he hh h₁
  exact ⟨f,v,hf.trans_le (mul_le_mul_of_nonneg_left hb hp.le),hv,
    ht.trans (mul_le_mul_of_nonneg_left (surcharge_fee h hk hh h₁ h₂) hp.le)⟩

def multiplier (d a : ℝ) (k : Cube m) := off m d * stepSize * target d a k

theorem choose_modes (h : Size m d) (ha : a ≤ 1/1400) (hb : b ≤ 1/320) :
    ∃ f v : Cube m → ℝ, (∀ k, f k^2 ≤ stepSize*scale (p d k)) ∧
      (∀ k, multiplier d a k ≤ energy (kernel m d) k * (f k*v k-(f k*v k)^2/2)-b*f k^2) ∧
      ∀ k, energy (kernel m d) k * v k^2/2 ≤ off m d * stepSize * surcharge d k := by
  choose f v hf hv ht using select h ha
  have hh : b ≤ off m d * 0.0523 := by linarith only [hb,h.off.1]
  refine ⟨f,v,hf,fun k => ?_,fun k => ?_⟩
  · rw [p_energy h,multiplier]
    linarith only [mul_le_mul_of_nonneg_left (hv k) (off_pos h).le,
      mul_le_mul_of_nonneg_right hh (sq_nonneg (f k))]
  rw [p_energy h]
  linarith only [mul_le_mul_of_nonneg_left (ht k) (off_pos h).le]

end Window

end Kondo
