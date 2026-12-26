module

public import Kondo.PatchLeg
public import Kondo.EtaSpin
public import Kondo.Staggered

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

variable {η : V → ℝ}

theorem pair_vertex (g u : ℝ) :
    comm pairUp (g • exchange + (u/2) • (charge * charge)) = 0 := by
  rw [comm_eq,exchange_split,charge_square]
  simp +decide [pairUp,singlet,mul_add,add_mul,mul_sub,sub_mul,E_mul]

theorem pair_H (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (g u : ℝ) :
    weighted η pairUp * H o J g u = H o J g u * weighted η pairUp := by
  rw [H,mul_add,add_mul,(pair_kinetic ho hj hp).eq]
  congr 1
  apply comm_eq.mp
  rw [comm_sumR]
  exact sum_eq_zero fun i _ => by rw [weighted_local,pair_vertex,lift_zero,smul_zero]

theorem pair_charge : comm pairUp pairUpᵀ = charge := by
  simp +decide [comm,pairUp,charge,transpose_add,mul_add,add_mul,E_mul]
  abel

theorem centered_up : nBar false = (1/2:ℝ) • charge + elZ := by
  have h : charge = (lower false)ᵀ * lower false + (lower true)ᵀ * lower true - 1 := by
    rw [charge_number]; abel
  rw [nBar,elZ,h]
  module

namespace Levels

variable (L : Levels A) (T : ℝ)

theorem mean_q (hp : bipartite J η)
    (h : weighted η pairUp * A = A * weighted η pairUp) (j : V) :
    L.equilibrium T (atSite j charge) = 0 := by
  have hh := L.central T h (atSite j pairUpᵀ)
  rw [weighted_local,pair_charge,map_smul,smul_eq_mul] at hh
  apply (mul_eq_zero.mp hh).resolve_left
  intro he
  have hl := hp.1 j
  simp [he] at hl

theorem mean_el (h : total V plus * A = A * total V plus) (j : V) :
    L.equilibrium T (atSite j elZ) = 0 := by
  have hh := L.central T h (atSite j raiseCᵀ)
  rw [total_local,Fold.el_plus,lift_smul,map_smul,smul_eq_mul] at hh
  linarith

theorem mean_n (hp : bipartite J η) (h : weighted η pairUp * A = A * weighted η pairUp)
    (hs : total V plus * A = A * total V plus) (j : V) :
    L.equilibrium T (atSite j (nBar false)) = 0 := by
  rw [centered_up,lift_add,lift_smul,map_add,map_smul,L.mean_q T hp h,L.mean_el T hs,
    smul_zero,zero_add]

end Levels

end Kondo
