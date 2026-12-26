module

public import Kondo.GasInsert
public import Kondo.WickPairing

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

abbrev Point (X : Type) := X × Bool
abbrev Field (X : Type) := Bool × Point X
abbrev Mix (X : Type) := Bool × Field X

def low (x : Field X) : Mix X := (false,x)
def whole (x : Field X) : Mix X := (true,x)
def diagonalSpin (F : X → X → ℝ) (x y : Point X) : ℝ := if x.2 = y.2 then F x.1 y.1 else 0
def kernel (F : X → X → ℝ) := pairing (diagonalSpin F)
def mixed (F L : X → X → ℝ) (x y : Mix X) :=
  if x.1 ∧ y.1 then kernel F x.2 y.2 else kernel L x.2 y.2

theorem mixed_skew (F L : X → X → ℝ) (x y : Mix X) :
    mixed F L y x = -mixed F L x y := by
  simp only [mixed,and_comm,kernel]
  split <;> exact pairing_skew _ _ _

theorem mixed_low (F L : X → X → ℝ) (x y : Field X) :
    mixed F L (low x) (low y) = kernel L x y := by simp [mixed,low]

theorem mixed_whole (F L : X → X → ℝ) (x y : Field X) :
    mixed F L (whole x) (whole y) = kernel F x y := by simp [mixed,whole]

theorem mixed_left (F L : X → X → ℝ) (x y : Field X) :
    mixed F L (low x) (whole y) = kernel L x y := by simp [mixed,whole,low]

theorem mixed_right (F L : X → X → ℝ) (x y : Field X) :
    mixed F L (whole x) (low y) = kernel L x y := by simp [mixed,whole,low]

theorem kernel_sub (F L : X → X → ℝ) (x y : Field X) :
    kernel F x y - kernel L x y = kernel (F-L) x y := by
  simp only [kernel,pairing,diagonalSpin,Pi.sub_apply]
  split_ifs <;> ring

end Gas

end Kondo
