module

public import Kondo.CoilInvert
public import Kondo.RevKernel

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


def tone (s x : ℝ) := (s^2+9*(1-x))⁻¹
def partA (s : ℝ) (i j : ZMod N) := (s:ℂ)*even N (tone s) i j
def partB (s : ℝ) (i j : ZMod N) := odd N (tone s) i j

theorem tone_rev (s : ℝ) (k : Grid N) :
    Coil.radial N (tone s) k = (den s (honeyF k):ℂ)⁻¹ := by
  unfold Coil.radial tone rev Reverse.band den
  rw [show 9*(1-(1-‖honeyF k‖^2/9))=‖honeyF k‖^2 by ring,Complex.ofReal_inv]

theorem rowA (hs : 0 < s) (p : Bool) (i j : ZMod (L+3)) :
    row p p s (i,j) = -Complex.I*partA s i j := by
  rw [← invert (row p p s) i j,partA,even,four,four,← mul_div_assoc,← mul_div_assoc,
    Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [row_value _ _ k hs,ite_eq_left rfl,tone_rev,Bloch.diag]
  ring

theorem rowB (hs : 0 < s) (i j : ZMod (L+3)) :
    row true false s (i,j) = partB s i j := by
  rw [← invert (row true false s) i j,partB,odd,four,four]
  congr 1
  exact sum_congr rfl fun k _ => by simp [row_value _ _ k hs,tone_rev,off,div_eq_mul_inv]

theorem poleA (hs : 0 < s) (p : Bool) (i j : ZMod (L+3)) :
    pole (p,i,j) (p,0) s = ‖partA s i j‖^2 := by
  change ‖row p p s (i,j)‖^2 = _
  rw [rowA hs,norm_mul,norm_neg,Complex.norm_I,one_mul]

theorem poleB (hs : 0 < s) (i j : ZMod (L+3)) :
    pole (false,i,j) (true,0) s = ‖partB s i j‖^2 := by
  change ‖row true false s (i,j)‖^2 = _
  rw [rowB hs]

end Axis

end Kondo
