module

public import Kondo.RoutePoints

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

theorem mem_atoms {t : Atom} : t ∈ atoms ↔ t.1 ∈ cells ∧ t.2 ∈ box t.1.1 := by
  rw [atoms,mem_sigma,table,List.mem_toFinset]

theorem checks {e : Entry} (he : e ∈ cells) : e.1.1 ≤ 8 ∧ e.1.2.1 ≤ 8 ∧ e.1.2.2 ≤ 8 ∧
    0 < e.1.1 + e.1.2.1 + e.1.2.2 := by
  have ht := in_range
  rw [List.all_eq_true] at ht
  exact of_decide_eq_true (ht e he)

end Routes

end Kondo
