module

public import Kondo.WarmOpt
public import Kondo.WarmBound
public import Kondo.WarmScale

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

open Mirror

theorem susceptibility (o : V → ℕ) (hA : Aᵀ = A) (law : FiniteLaw A η)
    (ha : 0 < a) (hp : (n+1:ℝ)*a*T = 1) (f : V → ℝ)
    (hc : Cap (curvature o A a f - (1/2:ℝ) • (plane A o a f)^2) d)
    (he : ∀ s : ℝ, trace (slabStep o A a (s • f) ^ (n+1)) ^ 2 ≤
      Real.exp (2*(n+1:ℝ)*c*s^2) * trace (slabStep o A a 0 ^ (n+1)) ^ 2)
    (hb : Bᵀ = B) :
    0 ≤ energy A T B ∧
    (gibbs A T false (plane A o a f*B))^2 ≤ (c+d)*(a*energy A T B) := by
  obtain ⟨L⟩ := Levels.exists_of_symm hA
  have hz := (Real.exp_pos _).trans_le (L.part_min law T false)
  have hy := plane_symm o hA ha f
  refine ⟨energy_pos L hp hz ha hb,optimize L hp hz ha hy hb ?_⟩
  rw [← bridge_eq L hy]
  exact cost o hA L law ha hp f hc he

theorem grid (ht : 0 < T) (s : ℝ) (hs : 0 < s) :
    ∃ (n : ℕ) (a : ℝ), (n+1:ℝ)*a*T = 1 ∧ 1/(s+T) ≤ a ∧ a ≤ 1/s := by
  let n := ⌊s/T⌋₊
  have hx : n ≤ s/T := Nat.floor_le (by positivity)
  have hy : s/T < n+1 := Nat.lt_floor_add_one _
  refine ⟨n,1/((n+1:ℝ)*T),by field_simp,?_,?_⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (by linarith only [(le_div_iff₀ ht).mp hx])
  exact one_div_le_one_div_of_le hs ((div_lt_iff₀ ht).mp hy).le

end Warm

end Kondo
