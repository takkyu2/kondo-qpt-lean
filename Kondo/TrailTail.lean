module

public import Kondo.ConeMotion
public import Kondo.TimePhysical

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

def tail (A : Op V) (o : V → ℕ) (a : ℝ) (l : Label V) (n : ℕ) (s : ℝ) :=
  moving (-A) (leg o) (a/2) l s -
    ∑ k ∈ range n, ray A (leg o l) (-(s*(a/2))) k

theorem tail_cont (A : Op V) (o : V → ℕ) (a : ℝ) (l : Label V) (n : ℕ) :
    Continuous (tail A o a l n) := by
  unfold tail ray moving
  fun_prop

theorem tail_cap {A : Op V} (L : Levels A) (h : LocalCost o A 8)
    (ho : Function.Injective o) (ha : 0 < a) (ha' : a ≤ 1/256) (l : Label V)
    (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Cap (tail A o a l n s) ((1/30)^n) := by
  have ht : |-(s*(a/2))| * (2*8) ≤ (1:ℝ)/32 := by
    rw [abs_neg,abs_of_nonneg (mul_nonneg hs.1 (by positivity))]
    linarith [mul_le_of_le_one_left ha.le hs.2]
  have hh := (hasSum_nat_add_iff' n).mpr (ray_sum L h ho l ht (by norm_num))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num)).mul_right
    ((1/32:ℝ)^n)
  simp only [← pow_add] at hg
  rw [tail,moving_eq]
  refine (Cap.series (fun k => ray_cap h ho l (k+n) ht) hh hg).mono ?_
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ,pow_succ,mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num)
    (by norm_num) (by positivity)

end Growth

end Kondo
