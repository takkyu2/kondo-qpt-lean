module

public import Kondo.WindowPolyScale
public import Kondo.WindowPolyBudget
public import Kondo.WindowPolyProduct

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem posScale (ha : -1 ≤ x) (hb : x ≤ 1) : 0 < scale x := by
  rcases le_total x (-3/4) with h|ha
  · exact polyScale0 ha h
  rcases le_total x (-23/32) with h|ha
  · exact polyScale1 ha h
  rcases le_total x (-11/16) with h|ha
  · exact polyScale2 ha h
  rcases le_total x (-5/8) with h|ha
  · exact polyScale3 ha h
  rcases le_total x (-1/2) with h|ha
  · exact polyScale4 ha h
  rcases le_total x (0) with h|ha
  · exact polyScale5 ha h
  exact polyScale6 ha hb

theorem posBudget (ha : -1 ≤ x) (hb : x ≤ 1) : 0 < budget x := by
  rcases le_total x (-3/4) with h|ha
  · exact polyBudget0 ha h
  rcases le_total x (-5/8) with h|ha
  · exact polyBudget1 ha h
  rcases le_total x (-1/2) with h|ha
  · exact polyBudget2 ha h
  rcases le_total x (0) with h|ha
  · exact polyBudget3 ha h
  exact polyBudget4 ha hb

theorem posProduct (ha : -1/2 ≤ x) (hb : x ≤ 1) : 0 < 2*scale x*budget x - (1+2.1*x+0.0523*scale x)^2 := by
  rcases le_total x (-1/8) with h|ha
  · exact polyProduct0 ha h
  rcases le_total x (1/4) with h|ha
  · exact polyProduct1 ha h
  exact polyProduct2 ha hb

theorem scale_le (hx : |x| ≤ 1) : scale x ≤ 37 := by
  have h (n : ℕ) : x^n ≤ 1 := le_of_abs_le (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx)
  unfold scale
  linarith only [le_of_abs_le hx,h 2,h 3,h 4]

theorem regular_le (hx : |x| ≤ 1) : regular x ≤ 0 := by
  have h₁ := le_of_abs_le hx
  have h₂ := (abs_le.mp hx).1
  have ht := sq_nonneg (x-0.56)
  unfold regular
  rcases le_total x 0 with hh|hh
  · have hp : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
    linarith only [mul_le_mul_of_nonpos_left hp hh,hp,hh,h₂]
  have hp : x^2 ≤ x := by nlinarith
  linarith only [hp,hh,h₁,mul_nonneg hh ht,ht]

theorem charge_nonneg (hx : |x| ≤ 1) : 0 ≤ charge x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold charge
  split
  · exact le_rfl
  · next he =>
    have hh := posBudget hl hu
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr (lt_of_le_of_ne hu he))).mp
    rw [zero_mul,add_mul,mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm he)),mul_one]
    exact hh.le

theorem charge_cap (hx : |x| ≤ 1) : charge x ≤ 0.3439*(1-x)⁻¹ := by
  unfold charge
  split
  · next he => simp [he]
  exact add_le_of_nonpos_right (regular_le hx)

end Window

end Kondo
