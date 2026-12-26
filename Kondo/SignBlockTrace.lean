module

public import Kondo.SignBlocks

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

omit [DecidableEq S] [DecidableEq I] in
theorem Preserves.nonneg {P : Whole S I} (h : Preserves P) : 0 ≤ trace P := by
  have he : trace P = ∑ s, trace (blockAt P s s) := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    rfl
  rw [he]
  refine sum_nonneg fun s _ => ?_
  obtain ⟨D,_,A,ha⟩ := h s s
  dsimp only at ha
  rw [ha () (),trace_sum]
  refine sum_nonneg fun i _ => ?_
  rw [trace_kronecker]
  exact mul_self_nonneg _

end SpinSign

end Kondo
