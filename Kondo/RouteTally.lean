module

public import Kondo.RouteAtlas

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

def mult (a : ℕ) := if a = 0 then 1 else 2
def faces (p : Point) : ℕ := mult p.1 * mult p.2.1 * mult p.2.2

def number (p : Point) := (100*p.1 + 10*p.2.1 + p.2.2)

theorem tally :
    (cells.map (fun e => faces e.1)).sum = 1024 ∧
    (cells.map (fun e => faces e.1 * e.2)).sum = 59105652 := by
  decide +kernel

theorem in_range :
    cells.all (fun e => decide (e.1.1 ≤ 8 ∧ e.1.2.1 ≤ 8 ∧ e.1.2.2 ≤ 8 ∧
      0 < e.1.1 + e.1.2.1 + e.1.2.2)) = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem separate : (cells.map fun e => number e.1).Nodup := by decide +kernel

end Routes

end Kondo
