module

public import Kondo.GridProfile

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

def raw (f : Point → ℕ) := (cells.map fun e => faces e.1 * e.2 * f e.1).sum

def val (e : Entry) := (faces e.1 * e.2 : ℝ)

theorem raw_eq {f : Point → ℕ} (h : raw f = n) :
    ∑ e ∈ table, val e * (f e.1 : ℝ) = (n:ℝ) := by
  have he : ∑ e ∈ table, faces e.1 * e.2 * f e.1 = n := by
    rw [table,List.sum_toFinset _ cells_unique]
    exact h
  unfold val
  exact_mod_cast he

theorem datum0 : raw (fun _ => 1) = 59105652 := by decide +kernel

theorem datum1 : raw (fun p => p.1^2) = 52794928 := by decide +kernel

theorem datum2 : raw (fun p => p.2.1^2) = 52794928 := by decide +kernel

theorem datum3 : raw (fun p => p.2.2^2) = 52794928 := by decide +kernel

theorem datum4 : raw (fun p => p.1^4) = 478212352 := by decide +kernel

theorem datum5 : raw (fun p => p.2.1^4) = 478212352 := by decide +kernel

theorem datum6 : raw (fun p => p.2.2^4) = 478212352 := by decide +kernel

theorem datum7 : raw (fun p => p.1^2*p.2.1^2) = 122667680 := by decide +kernel

theorem datum8 : raw (fun p => p.1^2*p.2.2^2) = 122667680 := by decide +kernel

theorem datum9 : raw (fun p => p.2.1^2*p.2.2^2) = 122667680 := by decide +kernel

theorem val_pos (e : Entry) : 0 ≤ val e := by unfold val; positivity

end Grid

end Kondo
