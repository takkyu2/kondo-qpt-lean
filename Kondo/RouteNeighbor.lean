module

public import Kondo.RouteIdentity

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

def v3 (i j k : ℤ) : Z := ![i,j,k]

theorem flip_count (q : ℝ) (n : ℕ) (i j k : ℤ) :
    W q n (v3 (-i) j k) = W q n (v3 i j k) ∧
    W q n (v3 i (-j) k) = W q n (v3 i j k) ∧
    W q n (v3 i j (-k)) = W q n (v3 i j k) := by
  have he : flip 0 (v3 i j k) = v3 (-i) j k := by ext a; fin_cases a <;> simp [flip,v3]
  have hf : flip 1 (v3 i j k) = v3 i (-j) k := by ext a; fin_cases a <;> simp [flip,v3]
  have hg : flip 2 (v3 i j k) = v3 i j (-k) := by ext a; fin_cases a <;> simp [flip,v3]
  rw [← he,← hf,← hg,reflection,reflection,reflection]
  exact ⟨rfl,rfl,rfl⟩

theorem swap_first (q : ℝ) (n : ℕ) (i j k : ℤ) :
    W q n (v3 j i k) = W q n (v3 i j k) := by
  have he : perm (Equiv.swap 0 1) (v3 i j k) = v3 j i k := by
    ext a
    fin_cases a <;> simp [perm,v3,Equiv.swap_apply_def]
  rw [← he,perm_count]

theorem swap_last (q : ℝ) (n : ℕ) (i j k : ℤ) :
    W q n (v3 i k j) = W q n (v3 i j k) := by
  have he : perm (Equiv.swap 1 2) (v3 i j k) = v3 i k j := by
    ext a
    fin_cases a <;> simp [perm,v3,Equiv.swap_apply_def]
  rw [← he,perm_count]

end Routes

end Kondo
