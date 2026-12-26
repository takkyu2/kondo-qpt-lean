module

public import Kondo.RevSquare
public import Kondo.RevEven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

theorem even_integral (N : ℕ) [NeZero N] (m : ℕ) :
    (∫ s in Ioi 0, series (mom N) raise m s) = (π/12)*evenSum N m := by
  unfold series evenSum
  rw [integral_finsetSum _ (fun i _ => (raise_integrable i).const_mul _),Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,raise_integral]; ring

def shift (i : ℕ) := w (i+1)

theorem odd_integral (N : ℕ) [NeZero N] (m : ℕ) :
    (∫ s in Ioi 0, series (delta N) shift m s) = (π/6)*oddSum N m := by
  unfold series oddSum shift
  rw [integral_finsetSum _ (fun i _ => (w_int (i+1)).const_mul _),Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,w_integral]; ring

end Reverse

end Kondo
