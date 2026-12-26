module

public import Kondo.AxisOrbit
public import Kondo.RadialData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


def mark (a b : ZMod (L+3)) (y : Honey L) : ℝ :=
  (if y=(false,a,a) then 1 else 0) + (if y=(false,a,b) then 1 else 0) +
    (if y=(false,b,a) then 1 else 0)

theorem mark_sum (a b : ZMod (L+3)) : ∑ y : Honey L, mark a b y = 3 := by
  simp [mark,sum_add_distrib]
  norm_num

theorem mark_nn (a b : ZMod (L+3)) (y : Honey L) : 0 ≤ mark a b y := by
  unfold mark
  split_ifs <;> norm_num

theorem mark_min {a b i j : ZMod (L+3)} (h : Tri a b i j) :
    1 ≤ mark a b (false,i,j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [mark,ite_true] <;> split_ifs <;> norm_num

def bonus (x : ℝ) := x*(x-0.001782)
def addOn (y : Honey L) := bonus 0.01959*mark 0 1 y +
  bonus 0.007276*mark 1 (-1) y + bonus 0.003904*mark 2 (-3) y

theorem addon_sum (L : ℕ) :
    ∑ y : Honey L, addOn y = 3*(bonus 0.01959 + bonus 0.007276 + bonus 0.003904) := by
  simp only [addOn,sum_add_distrib,← Finset.mul_sum,mark_sum]
  ring

theorem basic {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 0.001782) (y : Honey L) :
    x^2 ≤ 0.001782*x+addOn y := by
  unfold addOn bonus
  linarith only [mul_le_mul_of_nonneg_left hx h,mark_nn 0 1 y,mark_nn 1 (-1) y,mark_nn 2 (-3) y]

theorem extra {x a : ℝ} (h : 0 ≤ x) (hx : x ≤ a) (ha : 0.001782 ≤ a) :
    x^2 ≤ 0.001782*x+bonus a := by
  unfold bonus
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a+x-0.001782 by linarith)]

end Axis

end Kondo
