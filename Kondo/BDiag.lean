module

public import Kondo.L2

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Resp

variable {I V : Type} [Fintype I] [Fintype V] {M : Matrix I V ℂ}

theorem len_form (x : I → ℂ) :
    star x ⬝ᵥ x = ((len x ^ 2 : ℝ) : ℂ) := by
  rw [len_sq,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem norm_entry (x : V → ℂ) :
    ((len (M *ᵥ x) ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
  rw [← len_form,Matrix.star_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec (star x) Mᴴ]

theorem norm_diag {a : V → ℝ} (h : Mᴴ * M = diagonal fun i => (a i : ℂ)) (x : V → ℂ) :
    len (M *ᵥ x) ^ 2 = ∑ i, a i * ‖x i‖^2 := by
  apply Complex.ofReal_injective
  rw [norm_entry,h,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,mul_left_comm,
    mul_comm (conj (x i)),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

theorem bound_diag {a : V → ℝ} {k : ℝ} (hk : 0 ≤ k) (ha : ∀ i, a i ≤ k^2)
    (h : Mᴴ * M = diagonal fun i => (a i : ℂ)) : Bound M k := by
  refine ⟨hk,fun x => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hk (len_pos _))
  rw [norm_diag h,mul_pow,len_sq,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)

theorem bound_exact {k : ℝ} (hk : 0 ≤ k)
    (h : Mᴴ * M = ((k:ℂ)^2) • (1 : Matrix V V ℂ)) : Bound M k := by
  refine bound_diag (a := fun _ => k^2) hk (fun _ => le_rfl) ?_
  rw [h]
  ext i j
  by_cases he : i = j <;> simp [he]

theorem bound_pointwise [DecidableEq I] {a : I → ℂ} {k : ℝ} (hk : 0 ≤ k) (ha : ∀ i, ‖a i‖ ≤ k) :
    Bound (diagonal a) k := by
  refine ⟨hk,fun x => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hk (len_pos _))
  rw [len_sq,mul_pow,len_sq,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

omit [Fintype V] in
theorem len_star (M : Matrix I V ℂ) (j : V) : len ((Mᴴ)ᵀ.col j) = len (M.col j) := by
  simp [len,Matrix.col]

theorem Bound.smul {k : ℝ} (h : Bound M k) (c : ℂ) : Bound (c • M) (‖c‖*k) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun x => ?_⟩
  rw [Matrix.smul_mulVec,len_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 _) (norm_nonneg _)

theorem Bound.mono {k l : ℝ} (h : Bound M k) (he : k ≤ l) : Bound M l :=
  ⟨h.1.trans he,fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right he (len_pos _))⟩

end Resp

end Kondo
