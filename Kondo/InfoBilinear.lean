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
theorem young (u v : I → ℝ) (b : ℝ) :
    2*b*(∑ i, u i*v i) ≤ (∑ i, (u i)^2) + b^2*(∑ i, (v i)^2) := by
  simp only [Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (u i-b*v i)]

omit [DecidableEq I] in
theorem cross_bound (u v : I → ℝ) (C : Matrix I I ℝ) (ha : 0 < a)
    (hu : ∑ i, (u i)^2 = b) (hv : ∑ i, (v i)^2 = b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2*a*(∑ i, ∑ j, u i*v j*C i j) -
      ((1-t)*(a*(∑ j, (∑ i, u i*C i j)^2)) + t*(∑ i, (∑ j, v j*C i j)^2)) ≤
      b*a^2/line a 1 t := by
  let z := a/line a 1 t
  let r := ∑ i, ∑ j, u i*v j*C i j
  have h1 : 2*z*r ≤ (∑ j, (∑ i, u i*C i j)^2) + z^2*b := by
    rw [← hv]
    convert young (fun j => ∑ i, u i*C i j) v z using 2
    unfold r
    rw [sum_comm]
    simp only [Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : 2*z*r ≤ (∑ i, (∑ j, v j*C i j)^2) + z^2*b := by
    rw [← hu]
    convert young (fun i => ∑ j, v j*C i j) u z using 2
    simp only [r,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hm : ((1-t)*a+t)*z = a := by
    have hp := (line_pos ha zero_lt_one ht).ne'
    dsimp [z]
    rw [show (1-t)*a+t = line a 1 t by rw [line_eq,mul_one],mul_div_cancel₀ _ hp]
  have he : b*a^2/line a 1 t = b*a*z := by dsimp [z]; ring
  rw [he]
  change 2*a*r - _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr ht.2) ha.le),
    mul_le_mul_of_nonneg_left h2 ht.1,congrArg (fun x => 2*x*r) hm,
    congrArg (fun x => b*z*x) hm]

end Info

end Kondo
