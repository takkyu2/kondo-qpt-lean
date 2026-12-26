module

public import Kondo.TablePauli

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

theorem turn_commute (o : V → ℕ) (i j : V) (u t : Bool) :
    Commute (atSite i (Kondo.turn u)) (c o j t) := by
  by_cases h : i = j
  · subst j
    rw [Commute,SemiconjBy,c,← mul_assoc,← jw_here,mul_assoc,← lift_mul,turn_lower,
      lift_mul,mul_assoc]
  exact site_even_c o h (turn_even u) t

theorem px_commute (o : V → ℕ) (i j : V) (t : Bool) :
    Commute (atSite i px) (c o j t) := by
  rw [px,lift_add]
  exact (turn_commute o i j true t).add_left (turn_commute o i j false t)

theorem pz_commute (o : V → ℕ) (i j : V) (t : Bool) :
    Commute (atSite i pz) (c o j t) := by
  rw [pz,lift_smul]
  exact (show Commute _ _ from z_c o i j t).smul_left _

theorem pauli_commute (o : V → ℕ) (i j : V) (t : Bool) (p : Tag) :
    Commute (atSite i (pauli p)) (c o j t) := by
  rw [pauli,lift_mul]
  apply Commute.mul_left
  · unfold bit
    split
    · exact px_commute _ _ _ _
    simp
  unfold bit
  split
  · exact pz_commute _ _ _ _
  simp

theorem pauli_commute_tr (o : V → ℕ) (i j : V) (t : Bool) (p : Tag) :
    Commute (atSite i (pauli p)) (c o j t)ᵀ := by
  have ht : (atSite i (pauli p))ᵀ = atSite i (bit pz p.2) * atSite i (bit px p.1) := by
    have hx : pxᵀ = px := by simp [px,add_comm]
    have hz : pzᵀ = pz := by simp [pz]
    rw [lift_transpose,pauli,transpose_mul,lift_mul]
    unfold bit
    split_ifs <;> simp [hx,hz]
  have hu : Commute (atSite i (pauli p))ᵀ (c o j t) := by
    rw [ht]
    apply Commute.mul_left
    · unfold bit
      split
      · exact pz_commute _ _ _ _
      simp
    unfold bit
    split
    · exact px_commute _ _ _ _
    simp
  simpa only [Commute,SemiconjBy,transpose_mul,transpose_transpose] using congrArg Matrix.transpose hu.eq.symm

end Gas

end Kondo
