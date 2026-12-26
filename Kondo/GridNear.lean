module

public import Kondo.RouteStart
public import Kondo.CubicQpos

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

open Routes

def γ (k : Cube m) := 1 - Cubic.Q k / 6

theorem gamma_eq (k : Cube m) :
    γ k = ((root (k 0)).re + (root (k 1)).re + (root (k 2)).re) / 3 := by
  rw [γ,qaxis,Fin.sum_univ_three]
  ring

@[simp] theorem gamma_zero (m : ℕ) : γ (0 : Cube m) = 1 := by norm_num [gamma_eq]

theorem root_abs {N : ℕ} [NeZero N] (i : ZMod N) : |(root i).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (root_norm _)

theorem gamma_abs (k : Cube m) : |γ k| ≤ 1 := by
  rw [gamma_eq,abs_le]
  have h1 := abs_le.mp (root_abs (k 0))
  have h2 := abs_le.mp (root_abs (k 1))
  have h3 := abs_le.mp (root_abs (k 2))
  constructor <;> linarith

theorem gamma_step (k : Cube m) (u : Z) :
    stepOp 0 (fun v => co k (castZ m v)) u =
      6 * γ k * co k (castZ m u) := by
  simp only [stepOp,zero_mul,zero_add,cast_add,cast_sub,cast_E,cos_pair,Fin.sum_univ_three]
  rw [gamma_eq]
  have hh (a : Axis) : co k (delta (a,true)) = (root (k a)).re := by
    simp [co,char_delta]
  simp only [hh]
  ring

theorem gamma_sum (hn : n ≤ m) :
    τ (fun k : Cube m => γ k ^ n) = W 0 n 0 / (6:ℝ)^n := by
  have he (v : Z) (hv : Routes.Inside m v) :
      τ (fun k => co k (castZ m v)) = start v := by
    simp only [τ,co_sum,Routes.cast_zero_iff (m:=m) (fun a => (hv a).trans_lt (by omega)),start]
    split
    · rw [div_self (volume m).ne']
    rw [zero_div]
  have hh := moment he (A := fun k : Cube m => 6*γ k) gamma_step 0 hn (inside_zero 0)
  have hx : castZ m 0 = 0 := by ext; simp [castZ]
  simp only [hx,co,char_zero,Complex.one_re,mul_one,add_zero,mul_pow,τ,← Finset.mul_sum,
    mul_div_assoc] at hh
  rw [eq_div_iff (by positivity),mul_comm]
  exact hh

end Grid

end Kondo
