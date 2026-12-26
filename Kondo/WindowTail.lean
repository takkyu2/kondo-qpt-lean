module

public import Kondo.WindowPos
public import Kondo.WindowCut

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

open Grid

def retries : ℕ := 10000000

theorem cost_rest (hm : 10^64 ≤ m) : rest m retries ≤ 0.0002 := by
  have ht : 90 ≤ retries := by decide
  have hs : retries ≤ m/4 := by unfold retries; omega
  have hr := walk_down ht hs (by omega : 2*(m/4) ≤ m)
  have hw : Reverse.wall retries ≤ 0.0002 := by
    have he := wall_upper retries
    rw [show (retries:ℝ) = 10000000 by norm_num [retries]] at he
    nlinarith only [he]
  linarith only [hr,hw,end_small hm rfl,Reverse.wall_pos (m/4)]

def surcharge (d : ℝ) (k : Cube m) :=
  1.0002*charge (p d k) + 0.4*(γ k^(2*retries)*(1-γ k)⁻¹)

theorem surcharge_bound (h : Size m d) :
    τ (fun k : Cube m => surcharge d k) ≤ 0.24596 := by
  have ht := cost_rest h.box
  unfold rest at ht
  simp only [surcharge,add,mul]
  linarith only [ht,charge_price h]

theorem surge_nn (h : Size m d) (k : Cube m) : 0 ≤ surcharge d k := by
  have hp := charge_nonneg (p_one h k)
  have hq := sub_nonneg.mpr (le_of_abs_le (gamma_abs k))
  unfold surcharge
  rw [pow_mul]
  positivity

theorem scale_error (h : Size m d) (k : Cube m) {u : ℝ} (hu : 0 ≤ u)
    (hc : u ≤ 0.36) (hb : u*(1-p d k) ≤ 3/10^12) :
    (1+u)^2 ≤ 1.0002 + 0.864 * γ k^(2*retries) := by
  have ht := linear_power (gamma_abs k) (2*retries)
  rw [show (↑(2*retries : ℕ):ℝ) = 20000000 by norm_num [retries]] at ht
  have hg : 0.8068*(1-γ k) ≤ 1-p d k := by
    rw [γ]
    linarith only [gap h k]
  have hv : u ≤ 0.00008 + 0.36 * γ k^(2*retries) := by
    linarith only [hb,mul_le_mul_of_nonneg_left ht hu,mul_le_mul_of_nonneg_left hg hu,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ γ k^(2*retries) by rw [pow_mul]; positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left hc hu,hu]

end Window

end Kondo
