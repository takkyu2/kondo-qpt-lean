module

public import Kondo.TimeLink
public import Kondo.GasSeam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T D V : Type} [DecidableEq T] [DecidableEq D] [Fintype D] [Fintype V]
  {o : T → ℕ} {C : T → D → ℝ → Op V} {w : T → ℝ}
  {A : Finset T} {i : T} {S R : Finset (T × D × D)}

variable [Fintype T]

theorem gas_expanded (hc : ∀ i d, Continuous (C i d)) {N : Branch T D → Finset (Branch T D)}
    {b q : Branch T D → ℝ} (p : Pieces N b (branchTerm o C w))
    (d : Dilute N b q) {k : ℝ} (hk : penalty N q univ ≤ k) :
    Below (exp (∑ i, w i • mixedTerm o (total C) (total C) {i}))
      (Real.exp k • assemble o (total C) w) := by
  have hs : ∀ s, (line (branchTerm o C w) univ s)ᵀ = line (branchTerm o C w) univ s := by
    intro s
    rw [branch_line _ hc,assemble_sym]
  have hy : (first (branchTerm o C w) univ)ᵀ = first (branchTerm o C w) univ := by
    rw [branch_first _ hc]
    simp [transpose_sum,mixedTerm]
  have h := gas_price p d univ hs hy hk
  rw [branch_first _ hc,← line_one,branch_line _ hc,one_smul] at h
  exact h

end Polymer

end Kondo
