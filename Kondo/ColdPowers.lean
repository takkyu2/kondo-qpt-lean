module

public import Kondo.ColdStable

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

open Interpolate

theorem Stable.one (he : Readout.Eigen K P q) : Stable P (fun _ => 1) := by
  intro i
  simp only [coeff,one_mul,he.2.1,apply_ite abs,abs_zero,abs_one,sum_ite_eq,
    mem_univ,↓reduceIte,le_refl]

theorem Stable.pow (he : Readout.Eigen K P q) (hw : Stable P w) (n : ℕ) :
    Stable P (fun k => w k^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Stable.one he
  | succ n ih => simp only [pow_succ]; exact Stable.mul he ih hw

theorem Stable.erase [DecidableEq V] (hw : Stable P w) (k : V)
    (hz : Stable P fun j => if j = k then w k else 0) (i : V) :
    ∑ j, |coeff P (fun j => if j = k then 0 else w j) i j| ≤ 2 := by
  have h (j : V) : (if j = k then 0 else w j) = w j - (if j = k then w k else 0) := by
    by_cases he : j = k <;> simp [he]
  simp only [coeff,h,sub_mul,sum_sub_distrib]
  apply (sum_le_sum (fun j _ => abs_sub _ _)).trans
  rw [sum_add_distrib]
  exact (add_le_add (hw i) (hz i)).trans (by norm_num)

end Cold

end Kondo
