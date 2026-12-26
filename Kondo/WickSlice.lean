module

public import Kondo.WickInsert

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

/-- The normal-ordered equal-time occupation block, with sign chosen for
annihilator first. Zero-energy modes contribute exactly one half. -/
def slice (T : ℝ) (x y : V × Bool) : ℝ :=
  green E T (0,x) (0,y)

def fibre (T : ℝ) (x : V × Bool) (k : V × Bool) : ℝ :=
  if k.2 = x.2 then Real.sqrt (fermi T (E.e k.1)) * E.U x.1 k.1 else 0

theorem fibre_le (T : ℝ) (x : V × Bool) :
    size (fibre E T x) ≤ 1 := by
  have hh := congrArg (fun U : Matrix V V ℝ => U x.1 x.1) E.right
  simp only [Matrix.mul_apply,transpose_apply,← sq,Matrix.one_apply_eq] at hh
  apply le_of_sq_le_sq _ zero_le_one
  rw [size_sq,Fintype.sum_prod_type,one_pow,← hh]
  refine sum_le_sum fun k _ => ?_
  simp [fibre,ite_pow,mul_pow,Real.sq_sqrt (f_pos _ _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (f_le _ _)

theorem fibre_dot (T : ℝ) (x y : V × Bool) :
    (-fibre E T x) ⬝ᵥ fibre E T y = slice E T x y := by
  rw [neg_dotProduct,dotProduct,Fintype.sum_prod_type]
  by_cases h : x.2 = y.2
  · simp [fibre,slice,green,h,← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (f_pos _ _)]
    ring
  simp [fibre,slice,green,h,Ne.symm h,ite_mul,mul_ite]

def sliceFactor (T : ℝ) : Factor (V × Bool) (slice E T) 1 where
  row x := -fibre E T x
  col := fibre E T
  pos := zero_le_one
  eq := fibre_dot E T
  cols := fibre_le E T
  rows x := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [size_sq] using pow_le_pow_left₀ (nonneg _) (fibre_le E T x) 2

end Wick

end Kondo
