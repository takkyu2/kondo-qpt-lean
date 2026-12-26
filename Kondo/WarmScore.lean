module

public import Kondo.WarmRate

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

theorem sym (L : Levels A) (hy : Yᵀ = Y) (i j : Config V) :
    L.rep Y j i = L.rep Y i j := by
  change (L.rep Y)ᵀ i j = _
  rw [← L.rep_trans,hy]

theorem score (L : Levels A) (hb : Bᵀ = B) (i : Config V) :
    L.rep (comm B (comm A B)) i i =
      ∑ j, 2 * (L.e j-L.e i) * (L.rep B i j)^2 := by
  rw [comm,map_sub,L.rep_mul,L.rep_mul]
  simp only [Matrix.sub_apply,Matrix.mul_apply,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [comm,map_sub,L.rep_mul,L.rep_self,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  rw [sym L hb i j]
  ring

theorem mass (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (X : Op V) :
    partitionQ A T false * gibbs A T false X = ∑ i, rate L a i^(n+1) * L.rep X i i := by
  rw [← mean hz,L.heat_trace]
  simp only [level_pow L hp]

theorem bill (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (hb : Bᵀ = B) :
    partitionQ A T false * dirichlet A (gibbs A T false) B =
      ∑ i, ∑ j, rate L a i^(n+1)*(L.e j-L.e i)*(L.rep B i j)^2 := by
  rw [dirichlet,← mul_div_assoc,mass L hp hz]
  simp only [score L hb,Finset.mul_sum,Finset.sum_div,Nat.cast_ofNat]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem overlap (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (Y : Op V) (hb : Bᵀ = B) :
    partitionQ A T false * gibbs A T false (Y*B) =
      ∑ i, ∑ j, rate L a i^(n+1)*L.rep Y i j*L.rep B i j := by
  rw [mass L hp hz,L.rep_mul]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sym L hb i j,mul_assoc]

end Warm

end Kondo
