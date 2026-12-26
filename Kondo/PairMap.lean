module

public import Kondo.CrossGram
public import Kondo.Tensor

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def sew (a b : Config W) : Config V :=
  Sum.elim a b ∘ (Equiv.ofBijective _ h).symm

omit [Fintype V] [Fintype W] in
@[simp] theorem sew_l (a b : Config W) (i : W) : sew h a b (l i) = a i := by
  change Sum.elim a b ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [Fintype W] in
@[simp] theorem sew_r (a b : Config W) (i : W) : sew h a b (r i) = b i := by
  change Sum.elim a b ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [Fintype W] in
theorem sew_all (x : Config V) : sew h (x ∘ l) (x ∘ r) = x := by
  funext y
  obtain ⟨i,rfl⟩ := h.2 y
  cases i <;> simp

def join : Config W × Config W ≃ Config V where
  toFun x := sew h x.1 x.2
  invFun x := (x ∘ l,x ∘ r)
  left_inv _ := Prod.ext (funext fun _ => sew_l _ _ _ _) (funext fun _ => sew_r _ _ _ _)
  right_inv := sew_all h

def raw : (Config V → ℝ) ≃ₗ[ℝ] Op W where
  toFun v := Matrix.of fun a b => v (sew h a b)
  invFun X x := X (x ∘ l) (x ∘ r)
  left_inv v := funext fun x => congrArg v (sew_all h x)
  right_inv X := by
    ext x y
    simp only [of_apply,show sew h x y ∘ l = x from funext (sew_l h _ _),
      show sew h x y ∘ r = y from funext (sew_r h _ _)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype V] [Fintype W] in
theorem raw_apply (v : Config V → ℝ) (x y : Config W) : raw h v x y = v (sew h x y) := rfl

theorem raw_pair (u v : Config V → ℝ) : pair (raw h u) (raw h v) = u ⬝ᵥ v := by
  unfold pair dotProduct
  rw [← Equiv.sum_comp (join h) (fun x => u x * v x), Fintype.sum_prod_type]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm]
  rfl

end Mirror

end Kondo
