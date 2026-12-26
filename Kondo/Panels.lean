module

public import Kondo.OneColor
public import Kondo.PSDR

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

abbrev Double (I : Type) := Matrix (Bool × I) (Bool × I) ℝ

variable {I : Type} [Fintype I]

def twin (A : Matrix I I ℝ) : Double I :=
  .of fun x y => if x.1 = y.1 then A x.2 y.2 else 0

def sliceM (X : Double I) (p q : Bool) : Matrix I I ℝ :=
  .of fun i j => X (p,i) (q,j)

omit [Fintype I] in
theorem twin_trans (A : Matrix I I ℝ) : (twin A)ᵀ = twin Aᵀ := by
  ext i j
  simp [twin,eq_comm]

omit [Fintype I] in
theorem at_twin (A : Matrix I I ℝ) (p q : Bool) (a b : I) :
    twin A (p,a) (q,b) = if p=q then A a b else 0 := rfl

theorem twin_mul (A : Matrix I I ℝ) (Y : Double I) (p q : Bool) :
    sliceM (twin A * Y) p q = A * sliceM Y p q := by
  ext i j
  simp [sliceM,Matrix.mul_apply,Fintype.sum_prod_type,at_twin]

theorem mul_twin (A : Matrix I I ℝ) (Y : Double I) (p q : Bool) :
    sliceM (Y * twin A) p q = sliceM Y p q * A := by
  ext i j
  simp [sliceM,Matrix.mul_apply,Fintype.sum_prod_type,at_twin]

theorem twin_apply (A : Matrix I I ℝ) (x : Bool × I → ℝ) (p : Bool) (i : I) :
    (twin A *ᵥ x) (p,i) = (A *ᵥ fun j => x (p,j)) i := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,at_twin]

theorem twin_product (A B : Matrix I I ℝ) : twin (A * B) = twin A * twin B := by
  ext ⟨p,i⟩ ⟨q,j⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,at_twin,Finset.sum_ite_irrel]

omit [Fintype I] in
theorem slice_trans (X : Double I) (p q : Bool) : sliceM Xᵀ p q = (sliceM X q p)ᵀ := rfl

omit [Fintype I] in
theorem slice_add (X Y : Double I) (p q : Bool) :
    sliceM (X+Y) p q = sliceM X p q + sliceM Y p q := rfl

omit [Fintype I] in
theorem slice_sub (X Y : Double I) (p q : Bool) :
    sliceM (X-Y) p q = sliceM X p q - sliceM Y p q := rfl

omit [Fintype I] in
theorem slice_smul (X : Double I) (t : ℝ) (p q : Bool) :
    sliceM (t • X) p q = t • sliceM X p q := rfl

omit [Fintype I] in
theorem slice_sum {D : Type} [Fintype D] (X : D → Double I) (p q : Bool) :
    sliceM (∑ i, X i) p q = ∑ i, sliceM (X i) p q := by
  ext a b
  simp [sliceM,Matrix.sum_apply]

abbrev Panels (V : Type) := Bits V → Double (Bits V)

def pane (X : Panels V) (p q : Bool) : ArrayM V := fun s => sliceM (X s) p q

omit [Fintype V] in
theorem panels_ext {X Y : Panels V} (h : ∀ p q, pane X p q = pane Y p q) : X = Y := by
  ext s ⟨p,i⟩ ⟨q,j⟩
  exact congrArg (fun Z : ArrayM V => Z s i j) (h p q)

theorem blocks (X Y : Panels V) :
    pairM X Y = ∑ p, ∑ q, pairM (pane X p q) (pane Y p q) := by
  simp only [pairM_entry,Fintype.sum_prod_type,pane,sliceM,of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (f := fun q s => ∑ i, ∑ j, X s (p,i) (q,j) * Y s (p,i) (q,j))]
  exact sum_congr rfl fun s _ => sum_comm

end Fold
end Kondo
