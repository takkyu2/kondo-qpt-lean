module

public import Kondo.SpinVal
public import Kondo.GasOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

variable {v : Config V → ℝ}

theorem diag_cap (hk : 0 ≤ k) (h : ∀ x, |v x| ≤ k) : Cap (diagonal v : Op V) k := by
  refine ⟨hk,fun x => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hk (nonneg _))
  rw [size_sq,mul_pow,size_sq,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diagonal_action,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (v i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem diag_fix (h : Commute (diagonal v) X) (f : ℝ → ℝ) :
    Commute (diagonal (fun x => f (v x))) X := by
  show _ * X = X * _
  ext i j
  have he := congrArg (fun A : Op V => A i j) h.eq
  simp only [diagonal_mul,mul_diagonal] at he ⊢
  by_cases hz : X i j = 0
  · simp [hz]
  rw [mul_comm (X i j)] at he ⊢
  rw [mul_right_cancel₀ hz he]

def root (t : ℝ) (v : Config V → ℝ) : Op V :=
  diagonal fun x => Real.sqrt (1-(t*v x)^2)

theorem root_sq (h : ∀ x, |t * v x| ≤ 1) :
    root t v * root t v + (t • diagonal v) * (t • diagonal v) = 1 := by
  have he (x : Config V) : 0 ≤ 1-(t*v x)^2 := by
    nlinarith [sq_abs (t*v x),abs_nonneg (t*v x),h x]
  simp only [root,← diagonal_smul,diagonal_mul_diagonal,Pi.smul_apply,smul_eq_mul]
  ext i j
  by_cases hi : i = j
  · subst j; simp [← sq,Real.sq_sqrt (he i)]
  simp [hi]

theorem root_small (ht : 0 ≤ t) (hv : ∀ x, |v x| ≤ k) (hk : t*k ≤ 1) :
    Cap (root t v - 1) (t^2*k^2) := by
  have he : root t v - 1 =
      diagonal (fun i => Real.sqrt (1-(t*v i)^2)-1) := by
    ext i j
    by_cases hi : i = j <;> simp [root,hi]
  rw [he]
  refine diag_cap (by positivity) fun i => ?_
  have hi : |t*v i| ≤ t*k := by rw [abs_mul,abs_of_nonneg ht]; gcongr; exact hv _
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow] at hs
  have hx := pow_le_pow_left₀ (abs_nonneg _) (hi.trans hk) 2
  rw [sq_abs,one_pow] at hx
  have hp := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hn := Real.sqrt_nonneg (1-(t*v i)^2)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t*v i),sq_nonneg (1-Real.sqrt (1-(t*v i)^2))]

end Probe

end Kondo
