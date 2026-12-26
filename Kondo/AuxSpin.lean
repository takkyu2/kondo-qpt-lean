module

public import Kondo.RKKY

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

structure Extra (o : V → ℕ) (η : V → ℝ) (B : Op V) (b : ℝ) : Prop where
  sym : Bᵀ = B
  idle : ∀ i t, comm (c o i t) B = 0
  spin : comm (total V plus) B = 0
  pair : comm (weighted η pairUp) B = 0
  bound : ∀ j, Cap (comm (atSite j locZ) B) b

theorem extra_rkky (o : V → ℕ) (η : V → ℝ) (K : V → V → ℝ) (c : ℝ)
    (h : ∀ i, |c| * ((5/4) * incidence K η i) ≤ b) :
    Extra o η (c • rkky K η) b := by
  refine ⟨by rw [transpose_smul,rkky_trans],?_,?_,?_,?_⟩
  · intro i t
    rw [comm_smulR,rkky_comm K η (spinPair_c o i t),smul_zero]
  · rw [comm_smulR,rkky_comm K η spinPair_plus,smul_zero]
  · rw [comm_smulR,rkky_comm K η (spinPair_eta η),smul_zero]
  intro j
  rw [comm_smulR]
  exact ((cap_at K η j).scale c).mono (h j)

namespace Extra

variable (h : Extra o η B b)
include h

theorem plus (J : V → V → ℝ) (g u : ℝ) :
    total V Kondo.plus * (H o J g u + B) = (H o J g u + B) * total V Kondo.plus := by
  rw [mul_add,add_mul,plus_H,comm_eq.mp h.spin]

theorem charge (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (g u : ℝ) :
    weighted η pairUp * (H o J g u + B) = (H o J g u + B) * weighted η pairUp := by
  rw [mul_add,add_mul,pair_H ho hj hp,comm_eq.mp h.pair]

theorem spin_skew (j : V) :
    (comm (atSite j locZ) B)ᵀ = -comm (atSite j locZ) B := by
  rw [comm_trans,h.sym,lift_transpose,z_trans,comm_swap]

theorem spin_idle (j i : V) (t : Bool) :
    comm (atSite j locZ) B * c o i t = c o i t * comm (atSite j locZ) B := by
  rw [comm,sub_mul,mul_sub,mul_assoc,mul_assoc B,← comm_eq.mp (h.idle i t),z_c,
    ← mul_assoc,z_c,← mul_assoc B,← comm_eq.mp (h.idle i t),mul_assoc,mul_assoc]

end Extra

end Kondo
