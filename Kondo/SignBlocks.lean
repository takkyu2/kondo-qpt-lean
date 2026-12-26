module

public import Kondo.SectorBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace SpinSign

open Choi Fold Sectors

variable {V S I : Type} [Fintype V] [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x : ℝ}

abbrev Whole (S I : Type) := Matrix (S × I × I) (S × I × I) ℝ

def blockAt (A : Whole S I) (s t : S) : Duo I :=
  Matrix.of fun i j => A (s,i) (t,j)

def Preserves (A : Whole S I) : Prop := ∀ s t, Choi.Good (fun _ _ : Unit => blockAt A s t)

variable {P Q : Whole S I}

omit [DecidableEq S] [DecidableEq I] [Fintype I] [Fintype S] in
theorem block_add (P Q : Whole S I) (s t : S) :
    blockAt (P+Q) s t = blockAt P s t + blockAt Q s t := rfl

omit [DecidableEq S] [DecidableEq I] [Fintype I] [Fintype S] in
theorem block_scale (x : ℝ) (P : Whole S I) (s t : S) :
    blockAt (x • P) s t = x • blockAt P s t := rfl

omit [Fintype S] [Fintype I] in
theorem block_id (s t : S) :
    blockAt (1 : Whole S I) s t = if s = t then 1 else 0 := by
  ext i j
  by_cases hs : s = t <;> simp [blockAt,Matrix.one_apply,hs]

omit [DecidableEq S] [DecidableEq I] in
theorem block_mul (P Q : Whole S I) (s t : S) :
    blockAt (P*Q) s t = ∑ r, blockAt P s r * blockAt Q r t := by
  ext i j
  rw [blockAt,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  rfl

omit [DecidableEq S] [DecidableEq I] in
theorem Preserves.mul (h : Preserves P) (k : Preserves Q) : Preserves (P*Q) := by
  intro s t
  rw [block_mul]
  exact Choi.Good.sum (A := fun r (_ _ : Unit) => blockAt P s r * blockAt Q r t)
    univ fun r => (h s r).mul (k r t)

omit [Fintype S] [Fintype I] in
theorem identity : Preserves (1 : Whole S I) := by
  intro s t
  rw [block_id]
  split
  · exact Choi.Good.one
  exact Choi.Good.zero

theorem Preserves.pow (h : Preserves P) (n : ℕ) : Preserves (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact identity
  | succ n ih => rw [pow_succ]; exact ih.mul h

end SpinSign

end Kondo
