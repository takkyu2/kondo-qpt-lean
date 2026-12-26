module

public import Kondo.SpringHalf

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


variable {h s : ℝ}

def level (h : ℝ) := (1+h/2)*(9+h^2)
def rate (h : ℝ) := 9/(9+h^2)
def width (h s : ℝ) := s^2+level h
def speed (h : ℝ) := 9*(1+h/2)

theorem denominator (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Torus N}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (hh : 0 ≤ h)
    (hb : scatter 1 u v ≤ 2*h^2) (j : Torus N) (s : ℝ) :
    (den s (honeyF j)+den s (honeyF (j+k)))/2 ≤
      width h s - speed h * left u v j := by
  have ht := Spring.pair_shift hu hv hk hk' j
  unfold den width level speed left
  nlinarith only [ht,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/2+‖pivot u v j‖/2),
    mul_nonneg hh (sq_nonneg (‖pivot u v j‖-h))]

theorem level_le (hh : 0 ≤ h) : 9 ≤ level h := by
  unfold level
  nlinarith [mul_nonneg hh (sq_nonneg h)]

theorem width_pos (hh : 0 ≤ h) (s : ℝ) : 0 < width h s := by
  unfold width
  nlinarith [level_le hh]

theorem rate_pos (h : ℝ) : 0 < rate h := by unfold rate; positivity
theorem rate_le (h : ℝ) : rate h ≤ 1 := by
  rw [rate,div_le_iff₀ (by positivity)]
  nlinarith

end Radial

end Kondo
