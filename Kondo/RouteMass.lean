module

public import Kondo.RouteMembership
public import Kondo.CubicProb

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
attribute [local irreducible] atoms table cells
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open Kondo.Cubic

def counts (m : ℕ) (x : Cube m) : ℝ :=
  ∑ t ∈ atoms, if castZ m t.2 = x then (t.1.2:ℝ) else 0

theorem counts_sum (f : Cube m → ℝ) :
    (∑ x, counts m x * f x) = ∑ t ∈ atoms, (t.1.2:ℝ) * f (castZ m t.2) := by
  simp only [counts,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem counts_total (m : ℕ) : Cubic.total (counts m) = 59105652 := by
  have he := counts_sum (m:=m) fun _ => 1
  simp only [mul_one,← Nat.cast_sum,volume_weights,Nat.cast_ofNat] at he
  exact he

theorem counts_pos (x : Cube m) : 0 ≤ counts m x := by
  unfold counts
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem counts_sym (m : ℕ) : Sym (counts m) := by
  intro x
  let flipZ := fun (t : Atom) => (⟨t.1,-t.2⟩ : Atom)
  have hi (t : Atom) (_ : t ∈ atoms) : flipZ (flipZ t) = t := by simp [flipZ]
  have ht (t : Atom) (h : t ∈ atoms) : flipZ t ∈ atoms := by
    have he := mem_atoms.mp h
    refine mem_atoms.mpr ⟨he.1,(box_iff ..).mpr fun a => ?_⟩
    rcases (box_iff ..).mp he.2 a with h1|h1 <;> simp [flipZ,h1]
  unfold counts
  refine sum_nbij' flipZ flipZ ht ht hi hi ?_
  intro t _
  have hn : castZ m (-t.2) = -castZ m t.2 := by ext; simp [castZ]
  simp only [flipZ,hn,neg_eq_iff_eq_neg]

def prob (m : ℕ) (x : Cube m) := counts m x / 59105652

theorem prob_ok (m : ℕ) : Prob (prob m) := by
  have ht := counts_total m
  have he := prob_of_row (counts_sym m) counts_pos (by linarith : 0 < Cubic.total (counts m))
  rw [ht] at he
  exact he

end Routes

end Kondo
