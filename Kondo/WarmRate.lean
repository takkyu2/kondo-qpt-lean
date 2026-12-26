module

public import Kondo.EdgePower
public import Kondo.GibbsQ
public import Kondo.SumIso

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

def rate (L : Levels A) (a : ℝ) (i : Config V) := Real.exp (-a*L.e i)

theorem rate_pos (L : Levels A) (a : ℝ) (i : Config V) : 0 < rate L a i := Real.exp_pos _

theorem ratio (L : Levels A) (a : ℝ) (i j : Config V) :
    rate L a i / rate L a j = Real.exp (a*(L.e j-L.e i)) := by
  unfold rate
  rw [← Real.exp_sub]
  congr 1
  ring

theorem level_pow (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (i : Config V) :
    rate L a i^(n+1) = Real.exp (-L.e i/T) := by
  have ht : T ≠ 0 := by intro h; simp [h] at hp
  unfold rate
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  rw [eq_div_iff ht]
  linear_combination - L.e i * hp

theorem rep_ext (L : Levels A) (h : L.rep X = L.rep Y) : X = Y := by
  have he (M : Op V) : L.U * L.rep M * L.Uᵀ = M := by
    rw [L.rep_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,L.right,one_mul,
      Matrix.mul_assoc,L.right,mul_one]
  rw [← he X,h,he]

theorem split_heat (L : Levels A) (a : ℝ) :
    slabHeat A (a/2) * slabHeat A (a/2) = slabHeat A a := by
  apply rep_ext L
  rw [L.rep_mul,rep_exp,rep_exp,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Real.exp_add]
  congr 1
  ring

theorem full_heat (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) :
    (slabHeat A a)^(n+1) = heat A T := by
  apply rep_ext L
  rw [rep_power,rep_exp,diagonal_pow,L.heat_rep]
  exact congrArg diagonal (funext (level_pow L hp))

theorem partition (A : Op V) (T : ℝ) : trace (heat A T) = partitionQ A T false := by
  simp [partitionQ,selectQ]

theorem mean (hz : 0 < partitionQ A T false) (X : Op V) :
    trace (heat A T * X) = partitionQ A T false * gibbs A T false X := by
  change _ = _ * (trace (_ * (selectQ V false * X * selectQ V false)) / _)
  simp [selectQ,mul_div_cancel₀ _ hz.ne']

end Warm

end Kondo
