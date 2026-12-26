module

public import Kondo.RadialSlope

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


theorem fit8 : Fit 0.008 1.061 6.85 0.21 1.485 27.35 0.689 := by
  constructor <;> norm_num

theorem fit15 : Fit 0.015 1.062 6.8 0.21 1.473 27.65 0.67 := by
  constructor <;> norm_num

theorem fit30 : Fit 0.03 1.063 6.69 0.215 1.448 28.31 0.633 := by
  constructor <;> norm_num

theorem fit60 : Fit 0.06 1.068 6.46 0.222 1.403 29.66 0.565 := by
  constructor <;> norm_num

theorem fit100 : Fit 0.1 1.08 6.12 0.235 1.35 31.56 0.485 := by
  constructor <;> norm_num

theorem fit150 : Fit 0.15 1.104 5.64 0.255 1.293 34.14 0.395 := by
  constructor <;> norm_num

theorem fit200 : Fit 0.2 1.141 5.09 0.282 1.244 37.08 0.316 := by
  constructor <;> norm_num

theorem fit250 : Fit 0.25 1.195 4.46 0.322 1.202 40.56 0.245 := by
  constructor <;> norm_num

end Radial

end Kondo
