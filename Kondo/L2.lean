module

public import Kondo.Transitions

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Resp

variable {I V D : Type} [Fintype I] [Fintype V] [Fintype D]

def len (x : I → ℂ) := Real.sqrt (∑ i, ‖x i‖^2)

theorem len_sq (x : I → ℂ) : len x ^ 2 = ∑ i, ‖x i‖^2 := by
  rw [len,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem len_pos (x : I → ℂ) : 0 ≤ len x := Real.sqrt_nonneg _

theorem cauchy (x y : I → ℂ) :
    ∑ i, ‖x i‖ * ‖y i‖ ≤ len x * len y := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_pos _) (len_pos _))
  rw [mul_pow,len_sq,len_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem len_add (x y : I → ℂ) : len (x+y) ≤ len x + len y := by
  apply le_of_sq_le_sq _ (add_nonneg (len_pos _) (len_pos _))
  rw [add_sq,len_sq,len_sq,len_sq]
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2)
  simp only [add_sq,sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith [cauchy x y]

theorem len_smul (c : ℂ) (x : I → ℂ) : len (c • x) = ‖c‖ * len x := by
  apply (sq_eq_sq₀ (len_pos _) (mul_nonneg (norm_nonneg _) (len_pos _))).mp
  simp only [len_sq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]

def Bound (M : Matrix I V ℂ) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ x, len (M *ᵥ x) ≤ k * len x

variable {M N : Matrix I V ℂ} {L : Matrix V D ℂ} {k l : ℝ}

theorem Bound.add (h : Bound M k) (g : Bound N l) : Bound (M+N) (k+l) := by
  refine ⟨add_nonneg h.1 g.1,fun x => ?_⟩
  rw [Matrix.add_mulVec,add_mul]
  exact (len_add _ _).trans (add_le_add (h.2 x) (g.2 x))

theorem Bound.mul (h : Bound M k) (g : Bound L l) : Bound (M*L) (k*l) := by
  refine ⟨mul_nonneg h.1 g.1,fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec,mul_assoc]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (g.2 _) h.1)

omit [Fintype D] in
theorem Bound.col (h : Bound M k) (N : Matrix V D ℂ) (j : D) :
    len ((M*N).col j) ≤ k * len (N.col j) := h.2 (N.col j)

omit [Fintype I] [Fintype V] in
theorem col_add (M N : Matrix I V ℂ) (j : V) : (M+N).col j = M.col j + N.col j := rfl

omit [Fintype V] [Fintype D] in
theorem bilinear (M : Matrix D I ℂ) (N : Matrix I V ℂ) (i : D) (j : V) :
    ‖(M*N) i j‖ ≤ len (Mᵀ.col i) * len (N.col j) := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  exact cauchy (Mᵀ.col i) (N.col j)

end Resp

end Kondo
