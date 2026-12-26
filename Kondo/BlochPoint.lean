module

public import Kondo.BlochRight
public import Kondo.BlochFrequency

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {K : Honey L → Honey L → ℝ} {v : Bool → ℂ} {k : Point L}

def loss (v : Bool → ℂ) (k : Point L) (s : ℝ) (p : Point L) :=
  twin (v true) (v false) (honeyF p) (honeyF (p+k)) /
    (den s (honeyF p) * den s (honeyF (p+k)))

theorem energy_kernel (v : Bool → ℂ) (k : Point L) (hs : 0 < s) :
    energy (kernel s) v k = avg (loss v k s) := by
  let fee (p q : Bool) (t : Point L) :=
     ‖v p * ft (row p q s) t - v q * ft (row p q s) (t+k)‖^2
  have he (p : Bool) :
      (∑ j, kernel s (p,0) j * ‖v p-plane k v j‖^2) = ∑ q, avg (fee p q) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun q _ => frequency p q k v s
  rw [energy]
  simp only [he,Fintype.sum_bool,avg,← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp only [fee,row_value _ _ _ hs,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte,
    loss,← price _ _ _ _ hs,pieces]
  ring

theorem nonneg (v : Bool → ℂ) (k : Point L) (s : ℝ) :
    0 ≤ energy (kernel s) v k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end Bloch

end Kondo
