module

public import Kondo.RadialLoss
public import Kondo.BlochIntegral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h s : ℝ} {L : ℕ}
open Diffusion

def minor (N : ℕ) [NeZero N] (m : ℕ) (h : ℝ) (x y u v : ℂ) (s : ℝ) :=
  ∑ n ∈ range m, weight h n s * twinPart N n x y u v

theorem lower_avg (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Point L}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (hs : 0 < s) (hh : 0 ≤ h)
    (hb : scatter 1 u v ≤ 2*h^2) (hm : m < L+3) (r : Bool → ℂ) :
    minor (L+3) m h (r true) (r false) u v s ≤ DOS.avg (Bloch.loss r k s) := by
  let num (j : Point L) := twin (r true) (r false) (honeyF j) (honeyF (j+k))
  let F (j : Point L) := (∑ n ∈ range m, weight h n s * left u v j ^ n) * num j
  have hf (j : Point L) : F j ≤ Bloch.loss r k s j := by
    unfold F Bloch.loss
    apply (le_div_iff₀ (mul_pos (den_pos hs _) (den_pos hs _))).mpr
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by unfold num twin; positivity) (lower_poly hu hv hk hk' hs hh hb j m)
  refine le_trans (le_of_eq ?_) (DOS.avg_mono hf)
  rw [minor,DOS.avg]
  simp only [F,Finset.sum_mul]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [← weighted_avg (N := L+3) (n := n) (by omega) hu hv hk hk',DOS.avg,← mul_div_assoc,
    Finset.mul_sum]
  simp only [num,mul_assoc]

end Radial

end Kondo
