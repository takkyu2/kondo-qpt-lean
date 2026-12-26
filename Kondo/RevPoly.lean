module

public import Kondo.RevSeries
public import Kondo.RevNumeral
public import Kondo.RevIntegral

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

open MeasureTheory Set
variable {s d : ℝ}

theorem poly_integrable (N : ℕ) [NeZero N] (m : ℕ) : IntegrableOn (poly N m) (Ioi 0) :=
  integrable_finsetSum _ fun n _ => (w_int n).const_mul _

theorem poly_integral (N : ℕ) [NeZero N] (m : ℕ) :
    (∫ s in Ioi 0, poly N m s) = (π/6)*acc N m := by
  simp only [poly,integral_finsetSum _ (fun n _ => (w_int n).const_mul (mom N n)),
    integral_const_mul,w_integral,acc,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem poly_antitone (N : ℕ) [NeZero N] (m : ℕ) :
    AntitoneOn (poly N m) (Ici 0) := by
  intro s hs t ht hst
  have h : s^2+9 ≤ t^2+9 := by have := mem_Ici.mp hs; gcongr
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (mom_nn N n)
  rw [w_eq,w_eq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

end Reverse

end Kondo
