module

public import Kondo.RevIntegral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

variable {b : ℝ}

def baseAt (b s : ℝ) := b/(s^2+b)
def weight (b : ℝ) (n : ℕ) (s : ℝ) := baseAt b s ^ n / (s^2+b)

theorem scaled (hb : 0 < b) (n : ℕ) (s : ℝ) :
    weight b n s = (9/b) * Reverse.w n (3/√b*s) := by
  have hp : 0 < s^2+b := by positivity
  have he : (3/√b*s)^2+9 = 9*(s^2+b)/b := by
    rw [mul_pow,div_pow,sq_sqrt hb.le]
    field_simp
    ring
  have hh : 9/(9*(s^2+b)/b) = baseAt b s := by unfold baseAt; field_simp
  rw [weight,Reverse.w,Reverse.base,he,hh]
  field_simp

theorem weight_integral (hb : 0 < b) (n : ℕ) :
    (∫ s in Ioi 0, weight b n s) = π/(2*√b)*wall n := by
  have hy : 0 < 3/√b := by positivity
  simp only [scaled hb]
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hy,mul_zero,w_integral,smul_eq_mul]
  field_simp
  rw [sq_sqrt hb.le]
  ring

theorem weight_int (hb : 0 < b) (n : ℕ) : IntegrableOn (weight b n) (Ioi 0) := by
  by_contra hn
  have he := weight_integral hb n
  rw [integral_undef hn] at he
  have hw := wall_pos n
  exact (ne_of_lt (by positivity)) he

theorem baseAt_bound (hb : 0 < b) (s : ℝ) : 0 < baseAt b s ∧ baseAt b s ≤ 1 :=
  ⟨by unfold baseAt; positivity, (div_le_one (by positivity)).mpr (by linarith [sq_nonneg s])⟩

theorem weight_pos (hb : 0 < b) (n : ℕ) (s : ℝ) : 0 < weight b n s := by
  unfold weight baseAt
  positivity

end CWalk

end Kondo
