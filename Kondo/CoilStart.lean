module

public import Kondo.CoilRates
public import Kondo.CoilCode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


theorem startI (hv : 165 < N) : Start (cI N) innerA := by
  intro n hn
  have he := scale_in hv (by omega : n < 164)
  rw [realI,neg_inj,Complex.ofReal_inj] at he
  exact he

theorem startC (hv : 165 < N) : Start (cC N) farA := by
  intro n hn
  have he := scale_outer hv (by omega : n < 163)
  rw [realC (by omega),Complex.ofReal_inj] at he
  exact he

theorem startE (hv : 165 < N) : Start (cE N) skewB := by
  intro n hn
  have he := scale_skew hv (by omega : n < 163)
  rw [realE (by omega),neg_inj,Complex.ofReal_inj] at he
  exact he

theorem startV (hv : 165 < N) : Start (cV N) axisB := by
  intro n hn
  have he := scale_axis hv (by omega : n < 163)
  rw [realV (by omega),neg_inj,Complex.ofReal_inj] at he
  exact he

theorem startW (hv : 165 < N) : Start (cW N) farB := by
  intro n hn
  have he := scale_far hv (by omega : n < 162)
  rw [realW (by omega),Complex.ofReal_inj] at he
  exact he

theorem startZ (hv : 165 < N) : Start (cZ N) lastB := by
  intro n hn
  have he := scale_last hv (by omega : n < 162)
  rw [realZ (by omega),Complex.ofReal_inj] at he
  exact he

end Coil

end Kondo
