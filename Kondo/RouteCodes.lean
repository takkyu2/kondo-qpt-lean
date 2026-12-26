module

public import Kondo.RouteCost
public import Kondo.CWalkDValue

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open CWalk Reverse

def evenDigit (a : ℕ → ℕ) (i : ℕ) := pairSum a i * cat i
def oddDigit (a : ℕ → ℕ) (i : ℕ) := pairSum a i * cb (i+1)
def totE (a : ℕ → ℕ) (l : ℕ) := Reverse.weighted (evenDigit a) 24 l
def totO (a : ℕ → ℕ) (l : ℕ) := Reverse.weighted (oddDigit a) 28 l

theorem payE_code (a : ℕ → ℕ) (b : ℕ → ℝ) (ha : ∀ i, b i = a i / (6:ℝ)^i) (l : ℕ) :
    payE b l = totE a l / (24:ℝ)^l := by
  have he := weighted_sum (evenDigit a) (by norm_num : 0 < 24) l
  simp only [Nat.cast_ofNat] at he
  rw [payE,totE,he]
  refine sum_congr rfl fun i _ => ?_
  rw [CWalk.conv_formula a b 6 (fun j _ => ha j),evenDigit,Nat.cast_mul,cat_cast,wall_formula,
    show (24:ℝ)^i=6^i*4^i by rw [← mul_pow]; norm_num]
  field_simp

theorem payO_code (a : ℕ → ℕ) (b : ℕ → ℝ) (ha : ∀ i, b i = a i / (7:ℝ)^i) (l : ℕ) :
    payO b l = totO a l / (28:ℝ)^l / 4 := by
  have he := weighted_sum (oddDigit a) (by norm_num : 0 < 28) l
  simp only [Nat.cast_ofNat] at he
  rw [payO,totO,he,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [CWalk.conv_formula a b 7 (fun j _ => ha j),oddDigit,Nat.cast_mul,wall_formula,
    show (28:ℝ)^i=7^i*4^i by rw [← mul_pow]; norm_num,pow_succ]
  field_simp

end Routes

end Kondo
