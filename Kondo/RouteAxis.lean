module

public import Kondo.RouteNeighbor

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

theorem move0 (i j k : ℤ) :
    v3 i j k + E 0 = v3 (i+1) j k ∧ v3 i j k - E 0 = v3 (i-1) j k := by
  constructor <;> ext a <;> fin_cases a <;> simp [v3,E]

theorem move1 (i j k : ℤ) :
    v3 i j k + E 1 = v3 i (j+1) k ∧ v3 i j k - E 1 = v3 i (j-1) k := by
  constructor <;> ext a <;> fin_cases a <;> simp [v3,E]

theorem move2 (i j k : ℤ) :
    v3 i j k + E 2 = v3 i j (k+1) ∧ v3 i j k - E 2 = v3 i j (k-1) := by
  constructor <;> ext a <;> fin_cases a <;> simp [v3,E]

theorem cluster (q : ℝ) (n : ℕ) (i j k : ℤ) :
    W q (n+1) (v3 i j k) = q * W q n (v3 i j k) +
      ((W q n (v3 (i+1) j k) + W q n (v3 (i-1) j k)) +
        (W q n (v3 i (j+1) k) + W q n (v3 i (j-1) k)) +
        (W q n (v3 i j (k+1)) + W q n (v3 i j (k-1)))) := by
  rw [iter,stepOp,Fin.sum_univ_three,(move0 ..).1,(move0 ..).2,(move1 ..).1,
    (move1 ..).2,(move2 ..).1,(move2 ..).2]

theorem raise (q : ℝ) (n : ℕ) (i j k : ℤ) :
    (n+1:ℝ) * W q n (v3 (i+1) j k) =
      (n+1:ℝ) * W q n (v3 (i-1) j k) - i * W q (n+1) (v3 i j k) := by
  have ht := ibp q n (v3 i j k) 0
  rw [slope,(move0 ..).1,(move0 ..).2,show v3 i j k 0 = i from rfl] at ht
  linarith only [ht]

end Routes

end Kondo
