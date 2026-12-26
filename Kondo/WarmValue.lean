module

public import Kondo.WarmMarks
public import Kondo.WarmScore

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

def charge (L : Levels A) (a : ℝ) (n : ℕ) (i j : Config V) :=
  a*(L.e j-L.e i)*(rate L a i^(n+1)-rate L a j^(n+1))+
    2/(n+1:ℝ)*(rate L a i^(n+1)+rate L a j^(n+1))

theorem scale_eq (hp : (n+1:ℝ)*a*T = 1) : 2/(n+1:ℝ) = 2*a*T := by
  rw [div_eq_iff (by positivity)]
  linear_combination -2 * hp

theorem charge_nn (L : Levels A) (a : ℝ) (n : ℕ) (i j : Config V) :
    0 ≤ charge L a n i j := by
  have hx := rate_pos L a i
  have hy := rate_pos L a j
  exact add_nonneg (marks hx hy (ratio L a i j) n) (by positivity)

theorem square_total (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (hb : Bᵀ = B) :
    (∑ i, ∑ j, charge L a n i j * (L.rep B i j)^2) =
      2*a*partitionQ A T false*(dirichlet A (gibbs A T false) B+2*T*gibbs A T false (B^2)) := by
  let f := fun i j => a*(L.e j-L.e i+2*T)*rate L a i^(n+1)*(L.rep B i j)^2
  have hh (i j : Config V) : charge L a n i j*(L.rep B i j)^2 = f i j + f j i := by
    unfold f charge
    rw [scale_eq hp,sym L hb i j]
    ring
  simp only [hh,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  rw [show ∀ d x z : ℝ, 2*a*z*(d+2*T*x) = 2*a*(z*d)+4*a*T*(z*x) by intros; ring,
    bill L hp hz hb,sq B,overlap L hp hz B hb]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold f
  ring

theorem product_total (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (hy : Yᵀ = Y) (hb : Bᵀ = B) :
    (∑ i, ∑ j, 2*(rate L a i^(n+1)+rate L a j^(n+1))*L.rep Y i j*L.rep B i j) =
      4 * (partitionQ A T false * gibbs A T false (Y*B)) := by
  let f := fun i j => rate L a i^(n+1)*L.rep Y i j*L.rep B i j
  have hh (i j : Config V) : 2*(rate L a i^(n+1)+rate L a j^(n+1))*L.rep Y i j*L.rep B i j =
      2*(f i j + f j i) := by
    unfold f
    rw [sym L hb i j,sym L hy i j]
    ring
  simp only [hh,← Finset.mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i),overlap L hp hz Y hb]
  unfold f
  ring

end Warm

end Kondo
