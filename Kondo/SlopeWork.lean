module

public import Kondo.ReplaceK
public import Kondo.PathDelta

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem H_linear (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    H o J 0 u + g • total V exchange = H o J g u := by
  rw [H,H,total,add_assoc,Finset.smul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [zero_smul,zero_add,lift_add,lift_smul,lift_smul,add_comm]

theorem Levels.rkky_mean (L : Levels A) (T : ℝ) (hs : total V plus * A = A * total V plus)
    (K : V → V → ℝ) (η : V → ℝ) :
    L.equilibrium T (rkky K η) =
      ∑ i, -(3/2) * leadingAt K η (L.equilibrium T) i := by
  have hz (i j : V) : zz (L.equilibrium T) i j = zz (L.equilibrium T) j i := by
    symm
    simpa only [transpose_mul,lift_transpose,z_trans,zz] using
      (L.state T).2.1 (atSite i locZ * atSite j locZ)
  rw [rkky,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,leadingAt,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,L.spin_isotropic T hs,hz i j,pairWeight,Nat.cast_ofNat]
  ring

theorem Levels.slope_bound (L : Levels A) (T : ℝ)
    (hs : total V plus * A = A * total V plus)
    {d m k : ℝ} {r : V → ℝ} (h : Direct (L.equilibrium T) J η g u d m k r)
    (hg : 0 ≤ g) (hp : bipartite J η) (K : V → V → ℝ) :
    |L.equilibrium T (total V exchange) - 2*g*L.equilibrium T (rkky K η)| ≤
      3 * ∑ i, slopeLoss J K g u d m k r i := by
  rw [total,map_sum,L.rkky_mean T hs,Finset.mul_sum,← sum_sub_distrib,
    Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [(h.2.1 i).2,Nat.cast_ofNat]
  have hv := h.self hg hp K (L.state T) i
  rw [show 3*crossed (L.equilibrium T) i i - 2*g*(-(3/2)*leadingAt K η (L.equilibrium T) i) =
    3*(crossed (L.equilibrium T) i i + g*leadingAt K η (L.equilibrium T) i) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end Kondo
