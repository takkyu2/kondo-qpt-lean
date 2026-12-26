module

public import Kondo.WarmBridge
public import Kondo.WarmValue
public import Kondo.GroundOpt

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

def energy (A : Op V) (T : ℝ) (B : Op V) :=
  dirichlet A (gibbs A T false) B + 2*T*gibbs A T false (B^2)

theorem energy_pos (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (ha : 0 < a) (hb : Bᵀ = B) : 0 ≤ energy A T B := by
  have hh : 0 ≤ ∑ i, ∑ j, charge L a n i j * (L.rep B i j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (charge_nn L a n i j) (sq_nonneg _)
  rw [square_total L hp hz hb] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem optimize (L : Levels A) (hp : (n+1:ℝ)*a*T = 1) (hz : 0 < partitionQ A T false)
    (ha : 0 < a) (hy : Yᵀ = Y) (hb : Bᵀ = B)
    (hc : (∑ i, ∑ j, bridge (rate L a i) (rate L a j) n * (L.rep Y i j)^2) ≤
      2*c*partitionQ A T false) :
    (gibbs A T false (Y*B))^2 ≤ c*(a*energy A T B) := by
  apply quadratic_opt (mul_nonneg ha.le (energy_pos L hp hz ha hb))
  intro t
  have hh (i j : Config V) : t*(2*(rate L a i^(n+1)+rate L a j^(n+1))*L.rep Y i j*L.rep B i j)
      ≤ bridge (rate L a i) (rate L a j) n * (L.rep Y i j)^2 +
        t^2*(charge L a n i j*(L.rep B i j)^2) := by
    have he := mark_bound (rate_pos L a i) (rate_pos L a j) (ratio L a i j) n
      (L.rep Y i j) (t*L.rep B i j)
    unfold charge
    linarith only [he]
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hh i j
  simp only [← Finset.mul_sum,sum_add_distrib] at hs
  rw [product_total L hp hz hy hb,square_total L hp hz hb] at hs
  apply (mul_le_mul_iff_right₀ hz).mp
  unfold energy
  linarith only [hs,hc]

end Warm

end Kondo
