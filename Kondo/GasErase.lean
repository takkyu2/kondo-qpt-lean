module

public import Kondo.GasExp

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

theorem both (p : Pieces N w X) (d : Dilute N w q) (hi : i ∈ U)
    (v : Config V → ℝ) :
    size (pack X U *ᵥ v) ≤ Real.exp (3*q i) * size (pack X (U.erase i) *ᵥ v) ∧
    size (pack X (U.erase i) *ᵥ v) ≤ Real.exp (3*q i) * size (pack X U *ᵥ v) := by
  have hh := step_bound p d (U.erase i) v i
  have hq := d.q0 i
  constructor
  · have he : 1 + q i ≤ Real.exp (3*q i) := by
      linarith [Real.add_one_le_exp (3 * q i)]
    rw [pack_erase X hi,add_mulVec]
    refine (size_add _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right he (nonneg _)))
    rw [add_mul,one_mul]
    exact add_le_add le_rfl hh
  · have he : 1 ≤ Real.exp (3*q i) * (1-q i) :=
      (le_add_of_nonneg_right hq).trans (pay d i)
    refine (le_mul_of_one_le_left (nonneg _) he).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (backstep X hi v hh) (Real.exp_pos _).le

theorem erase_many (p : Pieces N w X) (d : Dilute N w q) (hs : S ⊆ U)
    (v : Config V → ℝ) :
    let c := Real.exp (3 * ∑ i ∈ U \ S, q i)
    size (pack X U *ᵥ v) ≤ c * size (pack X S *ᵥ v) ∧
    size (pack X S *ᵥ v) ≤ c * size (pack X U *ᵥ v) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    dsimp only
    by_cases he : U ⊆ S
    · simp [Subset.antisymm he hs]
    obtain ⟨i,hi,hS⟩ := not_subset.mp he
    have hsub : S ⊆ U.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun h => hS (h ▸ hj),hs hj⟩
    have hm : (U \ S).erase i = U.erase i \ S := by ext; simp; tauto
    rw [← sum_erase_add _ _ (mem_sdiff.mpr ⟨hi,hS⟩),hm,mul_add,Real.exp_add]
    obtain ⟨hl,hr⟩ := ih _ (erase_ssubset hi) hsub
    obtain ⟨hu,hd⟩ := both p d hi v
    constructor
    · rw [mul_comm (Real.exp _) (Real.exp _),mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
    · rw [mul_assoc]
      exact hr.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)

end Polymer

end Kondo
