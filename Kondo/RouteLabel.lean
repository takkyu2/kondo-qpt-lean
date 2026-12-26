module

public import Kondo.RouteLocal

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

abbrev Point := ℕ × ℕ × ℕ

def key (p : Point) : Z := v3 p.1 p.2.1 p.2.2
def address (m : ℕ) (p : Point) := castZ m (key p)

def Known (p : Point) (v : ℕ) := ∀ {m : ℕ} {d : ℝ}, CWalk.Size m d →
  (v:ℝ)/10^9 ≤ Cubic.kernel m d (address m p)

variable {v a b c : ℕ}

theorem Known.swap (h : Known (a,b,c) v) : Known (b,a,c) v := by
  intro m d hd
  have he : address m (b,a,c) = move (Equiv.swap 0 1) (address m (a,b,c)) := by
    ext i
    fin_cases i <;> simp [move,Equiv.swap_apply_def,address,key,v3,castZ]
  rw [he,Cubic.kernel_perm hd.pos]
  exact h hd

theorem Known.tail (h : Known (a,b,c) v) : Known (a,c,b) v := by
  intro m d hd
  have he : address m (a,c,b) = move (Equiv.swap 1 2) (address m (a,b,c)) := by
    ext i
    fin_cases i <;> simp [move,Equiv.swap_apply_def,address,key,v3,castZ]
  rw [he,Cubic.kernel_perm hd.pos]
  exact h hd

theorem known_site {t z : Z} {p : Point} (h : Local t z v) (he : z+z+t = key p) :
    Known p v := by
  intro m d hd
  rw [address,← he]
  exact h hd

end Routes

end Kondo
