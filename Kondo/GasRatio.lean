module

public import Kondo.GasRate
public import Kondo.GasMark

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

theorem backstep (X : Finset T → Op V) (h : i ∈ U) (v : Config V → ℝ)
    (hd : size (pack (pin X i) (U.erase i) *ᵥ v) ≤ q i * size (pack X (U.erase i) *ᵥ v)) :
    (1 - q i) * size (pack X (U.erase i) *ᵥ v) ≤ size (pack X U *ᵥ v) := by
  have g := size_add (pack X U *ᵥ v) ((-1:ℝ) • (pack (pin X i) (U.erase i) *ᵥ v))
  have ht : size ((-1:ℝ) • (pack (pin X i) (U.erase i) *ᵥ v)) =
      size (pack (pin X i) (U.erase i) *ᵥ v) := by simp [size]
  rw [ht,pack_erase X h,add_mulVec,neg_one_smul,add_neg_cancel_right] at g
  rw [pack_erase X h,add_mulVec]
  linarith

/-- Relative operator bound for a distinguished insertion. The induction only
uses actions on vectors, so no prior invertibility or commutativity is needed. -/
theorem ratio (p : Pieces N w X) (d : Dilute N w q) (U : Finset T) (v : Config V → ℝ)
    (m : Marked N w X G R b) (z : Bool) (hz : z = true → G ∅ = 0) :
    size (pack G U *ᵥ v) ≤ cost q b R U * rate q R U z * size (pack X U *ᵥ v) := by
  induction U using Finset.strongInductionOn generalizing G R b z with
  | _ U ih =>
    by_cases h : Disjoint R U
    · rw [m.free h,← mulVec_mulVec]
      cases z
      · simpa [rate,cost,mass_zero h] using (m.bound ∅).2 (pack X U *ᵥ v)
      · simp [hz rfl,rate,mass_zero h,size]
    obtain ⟨i,hi,hu⟩ := not_disjoint_iff.mp h
    have hX := ih _ (erase_ssubset hu) (p.single d.w0 i) false (by simp)
    simp only [rate,Bool.false_eq_true,↓reduceIte,mul_one] at hX
    have he := backstep (q := q) X hu v (hX.trans
      (mul_le_mul_of_nonneg_right (cost_one d _) (nonneg _)))
    have hG := ih _ (erase_ssubset hu) (m.next d.w0 p.self i) false (by simp)
    simp only [rate,Bool.false_eq_true,↓reduceIte,mul_one] at hG
    rw [pack_erase G hu,add_mulVec]
    exact (size_add _ _).trans ((add_le_add (ih _ (erase_ssubset hu) m z hz) (hG.trans
      (mul_le_mul_of_nonneg_right (cost_union d m.pos i) (nonneg _)))).trans
        (absorb d hi hu m.pos z (nonneg _) he))

theorem step_bound (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (v : Config V → ℝ) (i : T) :
    size (pack (pin X i) U *ᵥ v) ≤ q i * size (pack X U *ᵥ v) := by
  have h := ratio p d U v (p.single d.w0 i) false (by simp)
  simp only [rate,Bool.false_eq_true,↓reduceIte,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (cost_one d _) (nonneg _))

theorem relative (p : Pieces N w X) (d : Dilute N w q) (U : Finset T)
    (v : Config V → ℝ) (i : T) (m : Marked N w X G (N i) (2 * w i)) (hG : G ∅ = 0) :
    size (pack G U *ᵥ v) ≤ 2 * q i * (∑ j ∈ N i, q j) * size (pack X U *ᵥ v) := by
  have h := ratio p d U v m true (fun _ => hG)
  simp only [rate,↓reduceIte] at h
  have hb : cost q (2 * w i) (N i) U ≤ 2 * q i := by
    simpa only [cost,mul_assoc] using
      mul_le_mul_of_nonneg_left (cost_one (U := U) d i) (show (0:ℝ) ≤ 2 by norm_num)
  have hc : mass q (N i) U ≤ ∑ j ∈ N i, q j :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => d.q0 j)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hb hc (mass_pos d)
    (mul_nonneg (by norm_num) (d.q0 i))) (nonneg _))

end Polymer

end Kondo
