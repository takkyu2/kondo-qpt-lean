module

public import Kondo.LegCap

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

/-- A finite dependency neighbourhood. The gain condition only charges
neighbours of the newly inserted piece. -/
structure Dilute (N : T → Finset T) (w q : T → ℝ) : Prop where
  w0 : ∀ i, 0 ≤ w i
  q0 : ∀ i, 0 ≤ q i
  small : ∀ i, q i ≤ 1/3
  gain : ∀ i, w i * Real.exp (3 * ∑ j ∈ N i, q j) ≤ q i

def mass (q : T → ℝ) (R U : Finset T) := ∑ j ∈ U ∩ R, q j

def cost (q : T → ℝ) (b : ℝ) (R U : Finset T) := b * Real.exp (3 * mass q R U)

theorem mass_zero (h : Disjoint R U) : mass q R U = 0 := by
  simp [mass,disjoint_iff_inter_eq_empty.mp h.symm]

theorem mass_pos (d : Dilute N w q) : 0 ≤ mass q R U :=
  sum_nonneg fun j _ => d.q0 j

theorem mass_erase (hi : i ∈ R) (hu : i ∈ U) :
    mass q R U = mass q R (U.erase i) + q i := by
  have hh : U.erase i ∩ R = (U ∩ R).erase i := by ext; simp
  rw [mass,mass,hh,sum_erase_add _ _ (mem_inter.mpr ⟨hu,hi⟩)]

theorem mass_union (d : Dilute N w q) :
    mass q (R ∪ S) U ≤ mass q R U + ∑ j ∈ S, q j := by
  unfold mass
  rw [inter_union_distrib_left]
  refine le_trans ?_ (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := U) (s₂ := S))
      (fun j _ _ => d.q0 j)))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => d.q0 j)

theorem cost_erase (hi : i ∈ R) (hu : i ∈ U) :
    cost q b R U = cost q b R (U.erase i) * Real.exp (3 * q i) := by
  rw [cost,cost,mass_erase hi hu,mul_add,Real.exp_add,mul_assoc]

theorem cost_union (d : Dilute N w q) (hb : 0 ≤ b) (i : T) :
    cost q (b * w i) (R ∪ N i) U ≤ cost q b R U * q i := by
  unfold cost
  calc
    _ ≤ b * w i * Real.exp (3 * (mass q R U + ∑ j ∈ N i, q j)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mass_union d) (by norm_num))) (mul_nonneg hb (d.w0 _))
    _ = b * Real.exp (3 * mass q R U) * (w i * Real.exp (3 * ∑ j ∈ N i, q j)) := by
      rw [mul_add,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.gain _) (by positivity)

theorem cost_one (d : Dilute N w q) (i : T) :
    cost q (w i) (N i) U ≤ q i := by
  simpa [cost,mass] using (cost_union (R := ∅) (U := U) d zero_le_one i)

omit [DecidableEq T] in
theorem pay (d : Dilute N w q) (i : T) :
    1 + q i ≤ Real.exp (3 * q i) * (1 - q i) := by
  have h := d.small i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  nlinarith [d.q0 i]

end Polymer

end Kondo
