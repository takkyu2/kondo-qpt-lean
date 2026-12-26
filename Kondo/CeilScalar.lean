module

public import Kondo.CeilRates

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X V : Type} [Fintype X] {π : X → V} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {r d e a m T : ℝ} {s : Spins π} {S R B : Finset V}
  {f : Obs X} {p : Tag} {W : List (Field X)} {i : V} {t : V → ℝ}
  {v : View J F L}

theorem abs_dir {G : Dir → ℝ} {j : ℝ} {U : Dir → ℝ}
    (hg : ∀ z, |G z| ≤ j) (hu : ∀ z, |U z| ≤ a) :
    |∑ z, G z * U z| ≤ 3 * j * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z : Dir, j * a := sum_le_sum fun z _ => by
      rw [abs_mul]
      exact mul_le_mul (hg z) (hu z) (abs_nonneg _) ((abs_nonneg _).trans (hg z))
    _ = _ := by simp [Dir,mul_assoc]

theorem abs_dir_sg {G : Dir → ℝ} {j : ℝ} {σ U : Dir → ℝ}
    (hg : ∀ z, |G z| ≤ j) (hs : ∀ z, |σ z| = 1) (hu : ∀ z, |U z| ≤ a) :
    |∑ z, G z * σ z * U z| ≤ 3 * j * a :=
  abs_dir (fun z => by rw [abs_mul,hs,mul_one];exact hg z) hu

theorem abs_spin {G : Bool → ℝ} (p : Tag) (hg : ∀ z, |G z| ≤ a) :
    |∑ z, sg p z * G z| ≤ 2 * a := by
  rw [Fintype.sum_bool,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul,sg_abs,one_mul] <;> exact hg _

theorem abs_outer {G K H U : X → ℝ} (hg : ∀ z, |G z| ≤ H z)
    (hu : ∀ z, |U z| ≤ K z) : |∑ z, G z * U z| ≤ ∑ z, H z * K z := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg z) (hu z) (abs_nonneg _) ((abs_nonneg _).trans (hg z))

omit [Fintype X] in
theorem View.single_zero (v : View J F L) (q o : Bool) (x : X) (b : Bool) :
    v.single q o x b 0 W = 0 := by simp [View.single]; exact map_zero v.test

omit [Fintype X] in
theorem View.pair_zero (v : View J F L) (q : Bool) (x y : X) (p : Tag) :
    v.pair q x y p 0 W = 0 := by simp [View.pair,doubleWord]; exact map_zero v.test

end Gas

end Kondo
