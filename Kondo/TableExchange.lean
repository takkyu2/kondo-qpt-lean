module

public import Kondo.TableMatrix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

def localPair (a : Dir) (b : Bool) :=
  ((lower (flip (axis a) b))ᵀ * lower b) * pauli (axis a)

theorem switch_x : pauli (axis 0) = raiseS + raiseSᵀ := by simp [pauli,bit,axis,px]
theorem switch_j : pauli (axis 1) = raiseSᵀ - raiseS := by simp [pauli,bit,axis,px_pz]
theorem switch_z : pauli (axis 2) = (2:ℝ) • locZ := by simp [pauli,bit,axis,pz]

theorem exchange_pauli :
    (∑ a : Dir, cross (axis a) (axis a) • ∑ b, sg (axis a) b • localPair a b) =
      (4:ℝ) • exchange := by
  rw [show (∑ a : Dir, cross (axis a) (axis a) • ∑ b, sg (axis a) b • localPair a b) =
      ∑ a : Fin 3, cross (axis a) (axis a) • ∑ b, sg (axis a) b • localPair a b from rfl,
    Fin.sum_univ_three]
  simp only [Fintype.sum_bool,localPair,switch_x,switch_z,switch_j]
  norm_num [axis,cross,sg,flip,exchange,elZ,raiseC,transpose_mul,mul_add,mul_sub,sub_mul,
    add_mul,mul_smul_comm,smul_mul_assoc]
  module

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}


theorem lift_pair (o : V → ℕ) (i : V) (s t : Bool) :
    (c o i s)ᵀ * c o i t = atSite i ((lower s)ᵀ * lower t) := by
  rw [c,c,transpose_mul,jw_trans,mul_assoc,← mul_assoc (jw o i),jw_twice,one_mul,
    lift_transpose,lift_mul]

theorem fixed_spin (o : V → ℕ) (J : V → V → ℝ) (i : V) (p : Tag) (t : ℝ) :
    Slab.motion (kinetic o J) (atSite i (pauli p)) t = atSite i (pauli p) := by
  have h := neutral_kinetic o J i p
  rw [Slab.motion,← ((h.smul_right t).exp_right).eq,mul_assoc,neg_smul,exp_cancel',mul_one]

end Gas

end Kondo
