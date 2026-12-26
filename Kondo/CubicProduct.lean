module

public import Kondo.CubicAxis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

def walk (k : Cube m) := bump (k 0)*bump (k 1)*bump (k 2)

theorem walk_bound (k : Cube m) : 0 ≤ walk k ∧ walk k ≤ 1 := by
  obtain ⟨h0,h0'⟩ := bump_bounds (k 0)
  obtain ⟨h1,h1'⟩ := bump_bounds (k 1)
  obtain ⟨h2,h2'⟩ := bump_bounds (k 2)
  unfold walk
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) h2').trans
    ((mul_le_of_le_one_right h0 h1').trans h0')⟩

theorem walk_gap (k : Cube m) : 4*(1-walk k) ≤ Q k := by
  have h (i : Axis) : 2*(1-(root (k i)).re) = 4*(1-bump (k i)) := by unfold bump; ring
  rw [qaxis,Fin.sum_univ_three,h,h,h,walk]
  have h0 := bump_bounds (k 0)
  have h1 := bump_bounds (k 1)
  have h2 := bump_bounds (k 2)
  have he := (mul_le_of_le_one_right h0.1 h1.2).trans h0.2
  linarith only [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr h1.2),
    mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h2.2)]

theorem walk_stable (m n : ℕ) : Cold.Stable (@basis m) (fun k => walk k^n) :=
  Cold.Stable.pow (near_eigen m) (Cold.Stable.mul (near_eigen m)
    (Cold.Stable.mul (near_eigen m) (bump_stable m 0) (bump_stable m 1)) (bump_stable m 2)) n

@[simp] theorem walk_zero (m : ℕ) : walk (0 : Cube m) = 1 := by
  norm_num [walk,bump]

end Cubic

end Kondo
