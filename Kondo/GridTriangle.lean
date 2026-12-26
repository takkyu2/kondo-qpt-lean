module

public import Kondo.GridFold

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

def tri (f : ℕ → ℕ → ℕ → ℝ) (i : ℕ) :=
  f i i i + 3 * ∑ j ∈ range i,
    (f i i j + f i j j + 2 * ∑ l ∈ range j, f i j l)

theorem square (f : ℕ → ℕ → ℝ) (ht : ∀ i j, f i j = f j i) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i j =
      ∑ i ∈ range n, (f i i + 2 * ∑ j ∈ range i, f i j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ∑ i ∈ range n, f i n = ∑ i ∈ range n, f n i :=
      sum_congr rfl fun i _ => ht i n
    simp only [sum_range_succ,sum_add_distrib,he,ih]
    simp only [sum_add_distrib] at ih
    linarith only [ih]

theorem triangle (f : ℕ → ℕ → ℕ → ℝ) (hs : ∀ i j l, f i j l = f j i l)
    (ht : ∀ i j l, f i j l = f i l j) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range n, f i j l =
      ∑ i ∈ range n, tri f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ (i j : ℕ) : f i j n = f n i j := (ht i j n).trans (hs i n j)
    have h₂ (i j : ℕ) : f i n j = f n i j := hs i n j
    have hh := square (f n) (ht n) n
    rw [sum_add_distrib] at hh
    simp only [sum_range_succ,sum_add_distrib,h₁,h₂,ih]
    rw [tri,sum_add_distrib,sum_add_distrib]
    linarith only [hh]

end Grid

end Kondo
