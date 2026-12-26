module

public import Kondo.GramField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J K : V → V → ℝ} {F G H' : V → Op V} {A B : W → Op W}
  {u v w : Config V → ℝ}

variable {η f a b : V → ℝ} {Z : Atom}

def rows (K : V → V → ℝ) := fun i j => if i = j then ∑ x, K i x else 0

omit [Fintype V] [Fintype W] in
theorem RefKernel.other (hk : RefKernel l r K) (i j : W) :
    K (r i) (l j) = K (l i) (r j) := by
  rw [hk.sym]
  exact congrArg (fun A : Matrix W W ℝ => A i j) (Fold.real_pos_trans hk.pos)

include h in
theorem sum_same (hk : RefKernel l r K) (i : W) :
    ∑ x, K (r i) x = ∑ x, K (l i) x := by
  rw [split_sum h,split_sum h (K (l i))]
  simp only [hk.other,hk.same,add_comm]

omit [Fintype V] [Fintype W] in
include h in
theorem not_same (i j : W) : l i ≠ r j := fun hx => by
  have := @h.1 (.inl i) (.inr j) hx
  contradiction

include h in
theorem row_kernel (hk : RefKernel l r K) : RefKernel l r (rows K) := by
  constructor
  · intro i j
    by_cases he : i = j
    · rw [he]
    simp [rows,he,Ne.symm he]
  · intro i j
    have hl : l i = l j ↔ i = j := by
      simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inl i) (.inl j))
    have hr : r i = r j ↔ i = j := by
      simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inr i) (.inr j))
    simp only [rows,hl,hr,sum_same h hk]
  · have hv : (Matrix.of fun i j => rows K (l i) (r j)) = 0 := by
      ext i j
      simp [rows,not_same h i j]
    rw [hv]
    exact PosSemidef.zero

include h in
theorem neg_lap (hk : RefKernel l r K) : RefKernel l r (K - rows K) := by
  have hr := row_kernel h hk
  constructor
  · intro i j
    simp only [Pi.sub_apply,hk.sym i j,hr.sym i j]
  · intro i j
    simp only [Pi.sub_apply,hk.same,hr.same]
  · simpa only [Pi.sub_apply, rows,not_same h,ite_false,sub_zero] using hk.pos

theorem score_sub (J K : V → V → ℝ) (F : V → Op V) :
    score (J-K) F = score J F - score K F := by
  simp only [score,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem score_sym (hk : ∀ i j, K i j = K j i) (F : V → Op V) :
    (score K F)ᵀ = score K F := by
  simp only [score,transpose_sum,transpose_smul,transpose_mul,transpose_transpose]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hk j i]

end Mirror

end Kondo
