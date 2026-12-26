module

public import Kondo.JumpForm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ}
  (hw : Wall J η l r σ) (hp : bipartite J η)

def source (f k : V → ℝ) := M f + ∑ i, k i • atSite i elZ

def field (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (f k : V → ℝ) :=
  H o J g u + source f k

theorem el_trans : elZᵀ = elZ := by
  simp only [elZ,transpose_smul,transpose_sub,transpose_mul,transpose_transpose]

theorem field_symm (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (g u : ℝ)
    (f k : V → ℝ) : (field o J g u f k)ᵀ = field o J g u f k := by
  simp only [field,source,M,transpose_add,H_trans _ _ _ _ hj,Matrix.transpose_sum,
    transpose_smul,lift_transpose,z_trans,el_trans]

theorem source_eq (f k : V → ℝ) (v : Config V → ℝ) :
    reshape hw hp (source f k *ᵥ v) =
      source (f ∘ l) (k ∘ l) * reshape hw hp v +
      reshape hw hp v * source (-(f ∘ r)) (-(k ∘ r)) := by
  have h1 := fun i => (reshape_z hw hp v i).1
  have h2 := fun i => (reshape_z hw hp v i).2.1
  have h3 := fun i => (reshape_z hw hp v i).2.2.1
  have h4 := fun i => (reshape_z hw hp v i).2.2.2
  simp only [source,M]
  rw [sides hw.sides,sides hw.sides (fun i => k i • atSite i elZ)]
  simp only [add_mulVec,sum_mulVec,smul_mulVec,map_add,map_sum,map_smul,h1,h2,h3,h4,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Function.comp_apply,Pi.neg_apply,neg_smul,smul_neg,mul_neg]
  abel

theorem field_eq (hj : ∀ i j, J i j = J j i) (g u : ℝ) (f k : V → ℝ)
    (v : Config V → ℝ) :
    let A := field (ordering W) (partJ J l) g u (f ∘ l) (k ∘ l)
    let B := field (ordering W) (partJ J l) g u (-(f ∘ r)) (-(k ∘ r))
    reshape hw hp (field (priority hw.sides) J g u f k *ᵥ v) =
      act (wallJ J η l r σ) A B (reshape hw hp v) := by
  have hl : ∀ i j, partJ J l i j = partJ J l j i := fun i j => hj _ _
  dsimp only [act]
  rw [field_symm _ hl,field,add_mulVec,map_add,source_eq,reshape_H hw hp hj]
  simp only [field,mul_add,add_mul]
  abel

end Clifford

end Kondo
