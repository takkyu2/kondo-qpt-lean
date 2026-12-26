module

public import Kondo.InfoLine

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

omit [DecidableEq I] in
theorem log_compare (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (ha : ∀ x, 0 < α x)
    (he : (∑ i, ∑ j, w i j) = ∑ x, m x * α x)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, ∑ j, w i j * p i/line (p i) (q j) t) ≤ ∑ x, m x * α x^2/line (α x) 1 t) :
    (∑ i, ∑ j, w i j * Real.log (p i)) ≤
      (∑ i, ∑ j, w i j * Real.log (q j)) + ∑ x, m x * α x * Real.log (α x) := by
  let f := fun t => (∑ i, ∑ j, w i j * Real.log (line (p i) (q j) t)) -
      ∑ x, m x * α x * Real.log (line (α x) 1 t)
  let g := fun t => (∑ i, ∑ j, w i j * slope (p i) (q j) t) -
      ∑ x, m x * α x * slope (α x) 1 t
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (HasDerivAt.fun_sum (u := univ) (fun i _ =>
      HasDerivAt.fun_sum (u := univ) (fun j _ => line_deriv (hp i) (hq j) ht (w i j)))).sub
      (HasDerivAt.fun_sum (u := univ) (fun x _ => line_deriv (ha x) zero_lt_one ht (m x*α x)))
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [interior_Icc] at ht
    apply nonneg_of_mul_nonneg_right _ ht.1
    simp only [g,mul_sub,Finset.mul_sum,slope_eq (hp _) (hq _) ht',
      slope_eq (ha _) zero_lt_one ht',sum_sub_distrib,he,
      show ∀ x, m x * α x * α x = m x * α x^2 by intro x; ring]
    linarith only [hr t ht']
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,line,zero_mul,add_zero,one_mul,add_sub_cancel,Real.log_one,mul_zero,
    sum_const_zero,sub_zero] at hh
  linarith only [hh]

end Info

end Kondo
