module

public import Kondo.GridAlias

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
variable [NeZero N]

theorem compare {v : Z} (hh : 8*n + l ≤ m) (hv : Routes.Inside l v) :
    moment (4*m+6) n v ≤ moment N n v := by
  induction n generalizing l v with
  | zero =>
    rw [moment_start,moment_start]
    by_cases ht : v=0
    · subst v
      simp [show (fun _ : Axis => (0:ZMod (4*m+6))) = 0 from rfl,
        show (fun _ : Axis => (0:ZMod N)) = 0 from rfl]
    have hm : castZ m v ≠ 0 := mt (Routes.cast_zero_iff (m:=m) (fun a => (hv a).trans_lt (by omega))).mp ht
    change (if castZ m v = 0 then (1:ℝ) else 0) ≤ _
    rw [ite_eq_right hm]
    split <;> norm_num
  | succ n ih =>
    rw [next,next]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (ih
      (show 8*n+(l+8) ≤ m by omega) ?_) (by positivity)
    intro a
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by
      have h1 := hv a
      have h2 := (limits ht).1 a
      omega)

theorem compare_zero (hn : 8*n ≤ m) :
    τ (fun k : Cube m => profile k^n) ≤ avg (fun k : Freq N => profile k^n) := by
  have he := compare (N:=N) hn (inside_zero 0)
  rw [moment_zero,moment_zero] at he
  exact he

end Grid

end Kondo
