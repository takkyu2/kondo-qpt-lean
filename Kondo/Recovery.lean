module

public import Kondo.SlabTail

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

theorem first_tail (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r < 1) (i : V) :
    Cap (insertion A o a i - atSite i elZ) (a*r/(1-a*r)) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (inserted h ho ha hr i)
  rw [sum_range_one,term_zero ho,pow_zero,one_smul] at hs
  refine Cap.series (fun n => cap_scaled h ho ha i (n+1)) hs ?_
  simp only [pow_add,pow_one]
  rw [div_eq_inv_mul]
  exact (hasSum_geometric_of_lt_one (mul_nonneg ha h.1) hr).mul_right _

def recovery (A : Op V) (o : V → ℕ) (g u a : ℝ) (i : V) :=
  (8/(a*g)) • (insertion A o (2*a) i - insertion A o a i + (a*u/4) • insertion A o a i)

theorem recover_eq (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hg : 0 < g) (ha : 0 < a) (u : ℝ) (i : V) :
    recovery (H o J g u) o g u a i - atSite i locZ =
      (8/(a*g)) • ((remainder (H o J g u) o (2*a) i - remainder (H o J g u) o a i)
        + (a*u/4) • (insertion (H o J g u) o a i - atSite i elZ)) := by
  have he : ((8/(a*g)) * (a*g/8)) = 1 := by field_simp
  rw [recovery,remainder,remainder,term_zero ho,term_one ho hj]
  conv_lhs =>
    rhs
    rw [← one_smul ℝ (atSite i locZ),← he, mul_smul]
  rw [← smul_sub]
  congr 1
  module

theorem residual_le (h : LocalCost o A r) (ho : Function.Injective o) (ha : 0 ≤ a)
    (hr : a*r ≤ 1/2) (i : V) : Cap (remainder A o a i) (2*(a*r)^2) := by
  refine (cap_remainder h ho ha (by linarith) i).mono ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-a*r)]
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (a*r))]

theorem recover_cap (h : LocalCost o (H o J g u) r)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hg : 0 < g) (hu : 0 ≤ u) (ha : 0 < a) (hr : 4*a*r ≤ 1) (i : V) :
    Cap (recovery (H o J g u) o g u a i - atSite i locZ) (a*(80*r^2+4*u*r)/g) := by
  have hx := residual_le h ho (by positivity : 0 ≤ 2*a) (by linarith) i
  have hy := residual_le h ho ha.le (by linarith) i
  have ht := (first_tail h ho ha.le (by linarith) i).mono (b := 2*(a*r)) (by
    rw [div_le_iff₀ (by linarith : 0 < 1-a*r)]
    have := mul_nonneg ha.le h.1
    nlinarith [mul_le_mul_of_nonneg_right hr this])
  rw [recover_eq ho hj hg ha]
  refine (((hx.sub hy).add (ht.scale _)).scale _).mono ?_
  rw [abs_of_pos (by positivity : 0 < 8/(a*g)),abs_of_nonneg (by positivity : 0 ≤ a*u/4)]
  exact le_of_eq (by field_simp; ring)

end Slab

end Kondo
