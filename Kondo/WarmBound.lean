module

public import Kondo.WarmRate
public import Kondo.WarmRotate
public import Kondo.CapState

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

theorem cap_cost (L : Levels A) (law : FiniteLaw A η) (hp : (n+1:ℝ)*a*T = 1)
    (hc : Cap (D-(1/2:ℝ) • Y^2) d) :
    trace ((slabHeat A a)^(n+1)*Y^2) ≤
      2*trace (slabHeat A a * D * (slabHeat A a)^n) + 2*d*partitionQ A T false := by
  have hz := (Real.exp_pos _).trans_le (L.part_min law T false)
  have hh := (abs_le.mp (hc.mean (L.gibbs_state law T false))).1
  rw [map_sub,map_smul,smul_eq_mul] at hh
  rw [trace_cycle,full_heat L hp,mean hz,mean hz]
  linarith only [mul_le_mul_of_nonneg_left hh hz.le]

theorem cost (o : V → ℕ) (hA : Aᵀ = A) (L : Levels A) (law : FiniteLaw A η)
    (ha : 0 < a) (hp : (n+1:ℝ)*a*T = 1) (f : V → ℝ)
    (hc : Cap (curvature o A a f - (1/2:ℝ) • (plane A o a f)^2) d)
    (he : ∀ s : ℝ, trace (slabStep o A a (s • f) ^ (n+1)) ^ 2 ≤
      Real.exp (2*(n+1:ℝ)*c*s^2) * trace (slabStep o A a 0 ^ (n+1)) ^ 2) :
    let R := slabHeat A a
    let Y := plane A o a f
    paths R (R*Y) n + trace (R^(n+1)*Y^2) ≤ 2*(c+d)*partitionQ A T false := by
  have hz := (Real.exp_pos _).trans_le (L.part_min law T false)
  have hz' : trace ((slabHeat A a)^(n+1)) = partitionQ A T false := by
    rw [full_heat L hp,partition]
  have hh := comparison (c := c) (quadratic (slab_quad o hA ha f) (slabHeat A a))
    (show 0 ≤ trace ((slabHeat A a)^(n+1)) by rw [hz'];exact hz.le)
    (by simpa only [rotate_step o hA,split_heat L,zero_smul] using he)
  rw [hz'] at hh
  dsimp only
  linarith only [hh,cap_cost L law hp hc]

end Warm

end Kondo
