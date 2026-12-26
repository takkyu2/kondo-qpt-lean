module

public import Kondo.BlochChar
public import Kondo.BlochGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


theorem invert (hx : ‖x‖ = 1) : conj x = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]
  norm_num

theorem reval (z : ℂ) : (↑z.re : ℂ) = (z+conj z)/2 := by
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  apply Complex.ext <;> simp
  ring

theorem sqval (z : ℂ) : (↑(‖z‖^2) : ℂ) = z*conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem nz (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

def base (x y : ℂ) := 1+x+y
def triple (x y : ℂ) := (base x y ^3*conj (x*y)).re

end Reef

end Kondo
