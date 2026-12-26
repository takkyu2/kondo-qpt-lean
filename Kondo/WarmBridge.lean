module

public import Kondo.WarmSegment
public import Kondo.WarmScore
public import Kondo.WarmGeom

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Warm

open Pulse

variable {V : Type} [Fintype V] {P : ℝ → Op V} {A B C D X Y N : Op V}
  {o : V → ℕ} {η : V → ℝ} {n m k : ℕ} {a b c d u v x y τ T : ℝ}

theorem segment_eq (L : Levels A) (hy : Yᵀ = Y) (a : ℝ) (n k : ℕ) :
    segment (slabHeat A a) Y n k =
      ∑ i, ∑ j, rate L a i * (rate L a j^k * rate L a i^(n-k)) * (L.rep Y i j)^2 := by
  rw [segment,← L.trace_rep]
  simp only [L.rep_mul,rep_power,rep_exp,diagonal_pow,Matrix.trace,diag_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [diagonal_mul,diagonal_mul,sym L hy i j]
  simp only [Pi.pow_apply,rate,pow_succ]
  ring

theorem paths_eq (L : Levels A) (hy : Yᵀ = Y) (a : ℝ) (n : ℕ) :
    let R := slabHeat A a
    paths R (R*Y) n + trace (R^(n+1)*Y^2) =
      ∑ i, ∑ j, rate L a i * chain (rate L a j) (rate L a i) n * (L.rep Y i j)^2 := by
  dsimp only
  rw [split_paths]
  simp only [segment_eq L hy,chain,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem bridge_eq (L : Levels A) (hy : Yᵀ = Y) (a : ℝ) (n : ℕ) :
    let R := slabHeat A a
    paths R (R*Y) n + trace (R^(n+1)*Y^2) =
      ∑ i, ∑ j, bridge (rate L a i) (rate L a j) n * (L.rep Y i j)^2 := by
  dsimp only
  rw [paths_eq L hy]
  let f := fun i j => rate L a i * chain (rate L a j) (rate L a i) n * (L.rep Y i j)^2
  have hh : (∑ i, ∑ j, (f i j + f j i)/2) = ∑ i, ∑ j, f i j := by
    simp only [← Finset.sum_div,sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i)]
    ring
  rw [← hh]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold f bridge
  rw [sym L hy i j,chain_symm (rate L a j)]
  ring

end Warm

end Kondo
