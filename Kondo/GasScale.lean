module

public import Kondo.GasRatio

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

def scale (X : Finset T → Op V) (t : ℝ) (S : Finset T) := t^S.card • X S

theorem Pieces.scale {t : ℝ} (p : Pieces N w X) (ht : 0 ≤ t) :
    Pieces N (t • w) (Polymer.scale X t) := by
  refine ⟨p.self,p.symm,by simp [Polymer.scale,p.nil],zero_le_one,fun S => ?_,fun S Y _ hs => ?_⟩
  · simpa [Polymer.scale,prod_mul_distrib,abs_of_nonneg ht,abs_pow] using
      (p.start.bound S).scale (t^S.card)
  · have hd : Disjoint S Y := disjoint_left.mpr fun i hi =>
      disjoint_left.mp (hs i hi) (p.self i)
    simp only [Polymer.scale,p.start.split S Y (by simp) hs,card_union_of_disjoint hd,
      pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (t^S.card)]

omit [DecidableEq T] in
theorem Dilute.scale {t : ℝ} (d : Dilute N w q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Dilute N (t • w) (t • q) := by
  refine ⟨fun i => mul_nonneg ht.1 (d.w0 i),fun i => mul_nonneg ht.1 (d.q0 i),
    fun i => (mul_le_of_le_one_left (d.q0 i) ht.2).trans (d.small i),fun i => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (d.gain i)) ht.1
  apply mul_le_mul_of_nonneg_left _ (d.w0 _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_of_le_one_left (d.q0 j) ht.2) (by norm_num)

omit [Fintype V] in
theorem pin_sum (X : Finset T → Op V) (hi : i ∈ U) :
    pack (pin X i) U = ∑ S ∈ U.powerset, if i ∈ S then X S else 0 := by
  conv => lhs; rw [← insert_erase hi]
  conv => rhs; rw [← insert_erase hi]
  rw [pack, sum_powerset_insert (notMem_erase _ _),sum_powerset_insert (notMem_erase _ _)]
  have hs (S : Finset T) (hS : S ∈ (U.erase i).powerset) : i ∉ S :=
    fun h => notMem_erase _ _ (mem_powerset.mp hS h)
  simp only [pin,mem_insert_self,↓reduceIte,sum_const_zero,add_zero]
  rw [sum_eq_zero (s := (U.erase i).powerset)
    (f := fun S => if i ∈ S then X S else 0) (fun S hS => by simp [hs S hS]),zero_add]
  exact sum_congr rfl fun S hS => by simp [hs S hS]

omit [Fintype V] in
theorem pin_total (X : Finset T → Op V) (U : Finset T) :
    ∑ i ∈ U, pack (pin X i) U = ∑ S ∈ U.powerset, (S.card:ℝ) • X S := by
  rw [sum_congr rfl (fun i hi => pin_sum X hi),sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_ite_mem U S (fun _ => X S),inter_eq_right.mpr (mem_powerset.mp hS),sum_const,
    Nat.cast_smul_eq_nsmul]

end Polymer

end Kondo
