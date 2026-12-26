module

public import Kondo.RevCoeff
public import Kondo.RevWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

def evenSum (N : ℕ) [NeZero N] (m : ℕ) :=
  ∑ n ∈ range m, conv (mom N) n*(wall n/(n+1:ℝ))

def oddSum (N : ℕ) [NeZero N] (m : ℕ) :=
  ∑ n ∈ range m, conv (delta N) n*wall (n+1)

theorem even_digit (hn : n < 160) (hv : 160 < N) :
    conv (mom N) n*(wall n/(n+1:ℝ)) = evenInt n/(36:ℝ)^n := by
  have hh : n+1 ∣ cb n := by rw [central]; exact Nat.succ_dvd_centralBinom _
  have he (i : ℕ) (hi : i ≤ n) : mom N i = digit i / ((9:ℝ)^i*1) := by
    rw [mul_one]
    exact exact_moment check_160 (by omega) (by omega)
  rw [conv_formula _ _ _ he,wall_formula,evenInt,Nat.cast_mul,Nat.cast_div hh (by positivity),
    Nat.cast_add,Nat.cast_one,show (36:ℝ)^n=9^n*4^n by rw [← mul_pow]; norm_num]
  field_simp

theorem odd_digit (hn : n < 160) (hv : 160 < N) :
    conv (delta N) n*wall (n+1) = oddInt n/(36:ℝ)^n/324 := by
  have he := conv_formula (n := n) edgeDigit (delta N) 9 (fun i hi =>
    edge_formula (by omega) hv)
  rw [he,wall_formula,oddInt,Nat.cast_mul,pow_succ,show (36:ℝ)^n=9^n*4^n by
    rw [← mul_pow]; norm_num]
  field_simp
  ring

end Reverse

end Kondo
