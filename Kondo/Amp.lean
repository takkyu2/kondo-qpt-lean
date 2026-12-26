module

public import Kondo.Panels

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

def amplified (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (X : Panels V) (s : Bits V) :=
  twin (side o J g u s) * X s + X s * twin (side o J g u s) -
    (∑ i, u • (twin (occ i) * X s * (twin (occ i))ᵀ)) -
    ∑ i, (g/2) • (twin (swapAt o s i) * X (flip i s) * (twin (swapAt o s i))ᵀ)

def penalty (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (X : Panels V) : Panels V :=
  amplified o J g u X - e • X

theorem pane_action (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (X : Panels V)
    (p q : Bool) : pane (amplified o J g u X) p q = action o J g u (pane X p q) := by
  funext s
  simp only [pane,amplified,action,slice_add,slice_sub,slice_sum,slice_smul,twin_mul,
    mul_twin,twin_trans,occ_trans,repel,swapTerm]

theorem pane_penalty (o : V → ℕ) (J : V → V → ℝ) (g u e : ℝ) (X : Panels V)
    (p q : Bool) :
    pane (penalty o J g u e X) p q = action o J g u (pane X p q) - e • (pane X p q) := by
  rw [← pane_action]
  rfl

theorem pane_zero (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) : action o J g u 0 = 0 := by
  funext s
  simp [action,swapTerm,repel]

theorem action_trans (o : V → ℕ) (ht : ∀ i j, J i j = J j i) (g u : ℝ) (X : ArrayM V)
    (s : Bits V) : action o J g u (fun s => (X s)ᵀ) s = (action o J g u X s)ᵀ := by
  simp only [action,transpose_sub,transpose_sum,transpose_smul,transpose_add,
    transpose_mul,side_symm _ _ _ ht,repel,swapTerm,transpose_transpose,occ_trans,mul_assoc]
  rw [add_comm]

def symmetricCopy (X : ArrayM V) (s : Bits V) : Double (Bits V) :=
  .of fun i j => if i.1 = j.1 then 0 else if i.1 then X s i.2 j.2 else X s j.2 i.2

omit [Fintype V] in
theorem sym_copy (X : ArrayM V) (s : Bits V) :
    (symmetricCopy X s)ᵀ = symmetricCopy X s := by
  ext ⟨p,i⟩ ⟨q,j⟩
  cases p <;> cases q <;> rfl

omit [Fintype V] in
theorem sym_diag (X : ArrayM V) (p : Bool) : pane (symmetricCopy X) p p = 0 := by
  ext s a b
  simp [pane,sliceM,symmetricCopy]

omit [Fintype V] in
theorem sym_off (X : ArrayM V) : pane (symmetricCopy X) true false = X := rfl

omit [Fintype V] in
theorem sym_rev (X : ArrayM V) :
    pane (symmetricCopy X) false true = fun s => (X s)ᵀ := rfl

theorem sym_eigen (o : V → ℕ) (ht : ∀ i j, J i j = J j i) (g u e : ℝ) {X : ArrayM V}
    (hx : action o J g u X = e • X) :
    penalty o J g u e (symmetricCopy X) = 0 := by
  apply panels_ext
  intro p q
  rw [pane_penalty]
  change _ = 0
  cases p <;> cases q
  · rw [sym_diag,pane_zero,smul_zero,sub_zero]
  · rw [sym_rev]
    apply sub_eq_zero.mpr
    funext s
    rw [action_trans _ ht,hx,Pi.smul_apply,transpose_smul]
    rfl
  · rw [sym_off,hx,sub_self]
  · rw [sym_diag,pane_zero,smul_zero,sub_zero]

end Fold
end Kondo
