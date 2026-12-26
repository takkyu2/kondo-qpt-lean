module

public import Kondo.RevMoment

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

def sandwich (N : ℕ) [NeZero N] (n : ℕ) :=
  (n-3:ℝ)*mom N n ≤ (n+1-3:ℝ)*mom N (n+1) ∧
  (n+1-2:ℝ)*mom N (n+1) ≤ (n-2:ℝ)*mom N n

theorem propagate (hk : 100 ≤ k) (hn : k ≤ n) (hv : n+1 < N)
    (hh : sandwich N k) : sandwich N n := by
  induction n, hn using Nat.le_induction with
  | base => exact hh
  | succ n hn ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have hp : (100:ℝ) ≤ n+1 := by exact_mod_cast (by omega : 100 ≤ n+1)
    have ht := mom_rec hv
    have hl := slow hp (mom_nn _ _) ht (by linarith only [h1])
    have hu := fast hp (mom_nn _ _) ht (by linarith only [h2])
    unfold sandwich
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem spread {a b : ℝ} (hk : 100 ≤ k) (hn : k ≤ n) (hv : n < N)
    (hh : sandwich N k) (hl : a ≤ (k-3:ℝ)*mom N k) (hu : (k-2:ℝ)*mom N k ≤ b) :
    a ≤ (n-3:ℝ)*mom N n ∧ (n-2:ℝ)*mom N n ≤ b := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨hl,hu⟩
  | succ n hn ih =>
    obtain ⟨h1,h2⟩ := propagate hk hn hv hh
    obtain ⟨h3,h4⟩ := ih (by omega)
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨h3.trans h1,h2.trans h4⟩

end Reverse

end Kondo
