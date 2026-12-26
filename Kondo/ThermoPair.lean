module

public import Kondo.ThermoGibbs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

def transition (L : Levels A) (M : Levels B) (i j : Config V) := ((M.Uᵀ*L.U) j i)^2

theorem trans_symm (L : Levels A) (M : Levels B) (i j : Config V) :
    transition L M i j = transition M L j i := by
  rw [transition,transition,← transpose_apply (M.Uᵀ*L.U),transpose_mul,transpose_transpose]

theorem trans_pos (L : Levels A) (M : Levels B) (i j : Config V) :
    0 ≤ transition L M i j := sq_nonneg _

theorem trans_mass (L : Levels A) (M : Levels B) (i : Config V) :
    ∑ j, transition L M i j = 1 := by
  have hh : (M.Uᵀ*L.U)ᵀ * (M.Uᵀ*L.U) = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc M.U,
      M.right,one_mul,L.left]
  have he := congrArg (fun X : Op V => X i i) hh
  simpa only [Matrix.mul_apply,transpose_apply,transition,sq,Matrix.one_apply_eq] using he

theorem trans_mean (L : Levels A) (M : Levels B) (i : Config V) :
    L.rep B i i = ∑ j, transition L M i j * M.e j := by
  rw [rep_transition L M,Matrix.mul_apply]
  simp only [transition,mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

end Thermo

end Kondo
