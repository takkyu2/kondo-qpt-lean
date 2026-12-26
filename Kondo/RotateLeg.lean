module

public import Kondo.LegLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

namespace Levels

variable (L : Levels A)

theorem local_comm (T : ℝ) (hs : total V plus * A = A * total V plus) (i : V)
    (X : Atom) : L.equilibrium T (atSite i (comm plus X)) = 0 := by
  rw [← total_local]
  exact L.central T hs _

theorem local_isotropic (T : ℝ) (hs : total V plus * A = A * total V plus) (i : V) :
    L.equilibrium T (atSite i exchange) = 3 * crossed (L.equilibrium T) i i := by
  have h1 := L.local_comm T hs i (elZ * raiseSᵀ)
  have h2 := L.local_comm T hs i (raiseCᵀ * locZ)
  rw [comm_right,Fold.raise_el,z_plus,neg_mul,mul_smul_comm,lift_add,lift_neg,lift_smul,
    map_add,map_neg,map_smul,smul_eq_mul] at h1
  rw [comm_right,Fold.el_plus,Fold.raise_z,mul_neg,smul_mul_assoc,lift_add,lift_neg,
    lift_smul,map_add,map_neg,map_smul,smul_eq_mul] at h2
  rw [exchange,lift_add,lift_smul,lift_add,map_add,map_smul,map_add,smul_eq_mul,
    crossed,← lift_mul]
  linarith

end Levels

variable {η : V → ℝ}

theorem line_upgrade (L : Levels (H o J g u)) (E : Levels (oneBody J)) (d : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 ≤ T) (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1)
    (hr : ∀ i, legLoss E b d (3*g/4+u/2) i ≤ 1/10000) :
    LineBound L (L.eqm T) o g u (g*(7/16)+u/2) (g*(519/1000)+u/4) := by
  have hw := (line_norm L T ho hg hu).1
  have hs := plus_H o J g u
  have hc (i : V) := (abs_le.mp ((L.leg_z E ho hj (H_eom ho) hs ht hb hbt d i i hw).trans
    (hr i))).1
  apply line_sharp L T ho hg hu
  · intro i
    rw [L.local_isotropic T hs i]
    linarith [hc i]
  · intro i
    have h := abs_le.mp (L.leg_q E ho hj (H_eom ho) hs hp (pair_H ho hj hp g u)
      ht hb hbt d i hw)
    linarith [hr i]
  intro i
  rw [lift_mul]
  exact hc i

end Kondo
