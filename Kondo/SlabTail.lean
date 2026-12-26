module

public import Kondo.SlabSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Slab

variable {r q z : ℝ} {s n : ℕ} {X : Op V} {S : Finset V}

theorem marked_sum {x : ℝ} (hx : 0 ≤ x) (hl : x < 1) (q : ℝ) :
    HasSum (fun n : ℕ => ((n+2:ℕ):ℝ)*q*x^(n+2))
      (x*q*(1/(1-x)^2-1)) := by
  have hh := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖x‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hx])).mul_left q
  rw [← hasSum_nat_add_iff' 2] at hh
  rw [sum_range_succ,sum_range_one] at hh
  convert hh using 1
  · ext n
    ring
  · push_cast
    ring

theorem marked_tail (ha : LocalCost o A r) (ht : LocalCost o (A+B) r)
    (hb : LocalCost o B (r*q)) (hq : 0 ≤ q) (ho : Function.Injective o) (hp : 0 ≤ a)
    (hr : a*r < 1) (i : V) :
    Cap (remainder (A+B) o a i - remainder A o a i)
      (a*r*q*(1/(1-a*r)^2-1)) := by
  refine Cap.series ?_ ((remainder_sum ht ho hp hr i).sub (remainder_sum ha ho hp hr i))
    (marked_sum (mul_nonneg hp ha.1) hr q)
  intro n
  rw [← smul_sub]
  refine ((cap_term_diff ha ht hb hq ho i (n+2)).scale _).mono ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ a^(n+2)),mul_pow]
  exact le_of_eq (by ring)

def tailFee (a r g u : ℝ) := a*(3*g/4+u/2)*(1/(1-a*r)^2-1)

theorem perturb (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hz : 0 ≤ z) (hw : ∀ i, ∑ j, |J i j| ≤ z)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 2*z + (3*g/4+u/2) ≤ r)
    (hr : 0 < r) (hp : 0 ≤ a) (hl : a*r < 1) (i : V) :
    Cap (remainder (H o J g u) o a i - remainder (kinetic o J) o a i) (tailFee a r g u) := by
  have hc := (LocalCost.hopping ho hj hd hz hw).mono (show 2*z ≤ r by linarith)
  have ht := bare ho hj hd hz hw hg hu hb
  have hv : LocalCost o (total V (vertex g u)) (r*((3*g/4+u/2)/r)) := by
    rw [mul_div_cancel₀ _ hr.ne']
    exact LocalCost.site ho hg hu
  have hm := marked_tail hc ht hv (by positivity) ho hp hl i
  rw [mul_assoc a r,mul_div_cancel₀ _ hr.ne'] at hm
  exact hm

end Slab

end Kondo
