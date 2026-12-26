module

public import Kondo.SignField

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

omit [Fintype S] [Fintype I] in
theorem diag_smul (A : S → Matrix I I ℝ) (t : ℝ) :
    t • onDiag (fun s => drift (A s) (A s)) =
      onDiag (fun s => drift (t • A s) (t • A s)) := by
  ext ⟨s,i⟩ ⟨r,j⟩
  simp only [onDiag,of_apply,Matrix.smul_apply,drift,smul_kronecker,kronecker_smul,← smul_add]
  by_cases hh : s = r <;> simp [hh]

theorem thermal (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    Preserves (iso (Sectors.relabel o hp.1) (heat (H o J g u) T)) := by
  rw [heat,iso_exp,map_smul,iso_H ho hj hp,smul_sub,diag_smul,neg_div,
    neg_smul (1/T) (interaction o g u),sub_neg_eq_add,add_comm]
  exact with_drift ((interaction_pos o hg hu).scale (by positivity)) _

end SpinSign

end Kondo
