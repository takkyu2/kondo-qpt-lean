module

public import Kondo.GridEnd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

theorem high_power (hx : 0 ≤ x) (hy : 0.97 ≤ y) (hu : y ≤ 1)
    (h : 2.35*(1-y) ≤ 1-x) : x^80 ≤ y^180 := by
  let u := 1-y
  have hu' : 0 ≤ u := sub_nonneg.mpr hu
  have hv : u ≤ 0.03 := by unfold u; linarith
  have he : x ≤ y^2 * (1-u/3) := by
    have hy' : y = 1-u := by unfold u; ring
    rw [hy'] at h ⊢
    linarith only [h,hu',mul_le_mul_of_nonneg_right hv (sq_nonneg u),sq_nonneg u]
  have hs : (1-u/3)^2 ≤ 1-0.65*u := by nlinarith
  have ht : (1-u/3)^4 ≤ y := by
    rw [show 4=2*2 by decide,pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans
    have hy' : y = 1-u := by unfold u; ring
    rw [hy']
    nlinarith
  have hw : x^4 ≤ y^9 := by
    apply (pow_le_pow_left₀ hx he 4).trans
    rw [mul_pow,← pow_mul,show 9=2*4+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [show 80=4*20 by decide,show 180=9*20 by decide,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hw _

theorem mono_bound (hx : 0 ≤ x) (hy : x ≤ 1) (n : ℕ) :
    (n+1:ℝ)*x^n*(1-x) ≤ 1 := by
  have ht : (n+1:ℝ)*x^n ≤ ∑ i ∈ range (n+1), x^i := by
    rw [← Nat.cast_succ,← nsmul_eq_mul]
    have he := sum_le_sum (s := range (n+1)) (f := fun _ => x^n) (g := fun i => x^i)
      (fun i hi => pow_le_pow_of_le_one hx hy (Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa only [sum_const,card_range] using he
  refine (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hy)).trans ?_
  linarith only [geom_sum_mul x (n+1),pow_nonneg hx (n+1)]

end Grid

end Kondo
