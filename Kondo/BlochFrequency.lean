module

public import Kondo.BlochEigen
public import Kondo.BlochSlice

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

theorem transform (p q : Bool) (k t : Point L) (v : Bool → ℂ) (s : ℝ) :
    ft (fun y => (v p-plane k v (q,y))*row p q s y) t =
      v p * ft (row p q s) t - v q * ft (row p q s) (t+k) := by
  simp only [ft,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [plane,phase_left]
  ring

theorem frequency (p q : Bool) (k : Point L) (v : Bool → ℂ) (s : ℝ) :
    (∑ y, ‖row p q s y‖^2 * ‖v p-plane k v (q,y)‖^2) =
      avg (fun t => ‖v p * ft (row p q s) t - v q * ft (row p q s) (t+k)‖^2) := by
  have hh := parse (fun y => (v p-plane k v (q,y))*row p q s y)
  simp only [transform,norm_mul,mul_pow] at hh
  rw [avg,hh,mul_div_cancel_right₀ _ (by positivity)]
  exact sum_congr rfl fun i _ => mul_comm _ _

def kernel (s : ℝ) (i j : Honey L) := ‖freeR (honeyJ L) s i j‖^2

end Bloch

end Kondo
