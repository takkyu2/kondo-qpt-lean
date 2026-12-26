module

public import Kondo.InfoFrame
public import Kondo.InfoBilinear

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

def joint (α : I → ℝ) (U R : Matrix I I ℝ) (i j : I) := ∑ x, α x * U i x * R j x

omit [DecidableEq I] in
theorem join_sum (α : I → ℝ) (U R C : Matrix I I ℝ) :
    (∑ x, 2*α x*(∑ i, ∑ j, U i x * R j x * C i j)) =
      ∑ i, ∑ j, 2*joint α U R i j * C i j := by
  simp only [joint,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

theorem contract (hu : Frame U α p) (hr : Frame R (fun _ => 1) q) (ha : ∀ x, 0 < α x)
    (h1 : ∀ x, ∑ i, (U i x)^2 = m x) (h2 : ∀ x, ∑ j, (R j x)^2 = m x)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (C : Matrix I I ℝ) :
    (∑ i, ∑ j, (2*joint α U R i j*C i j - line (p i) (q j) t*(C i j)^2)) ≤
      ∑ x, m x*α x^2/line (α x) 1 t := by
  have hh := sum_le_sum (s := univ) fun x _ => cross_bound (fun i => U i x) (fun j => R j x)
    C (ha x) (h1 x) (h2 x) ht
  have h0 := hr.right C
  simp only [one_mul] at h0
  rw [sum_sub_distrib,join_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    hu.left,h0] at hh
  simpa only [line_eq,add_mul,mul_assoc (1-t),mul_assoc t,Finset.mul_sum,
    sum_sub_distrib,sum_add_distrib] using hh

end Info

end Kondo
