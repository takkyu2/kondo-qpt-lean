module

public import Kondo.SectorBase
public import Kondo.SectorExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Sectors

open Fold Choi Thermo

variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {u T : ℝ}

variable {P : Matrix (S × E) (S × E) ℝ}

omit [Fintype S] [Fintype E] in
theorem tile_single (s a : S) (p b : E) :
    tile s p (Pi.single (s,b) (1:ℝ)) (Pi.single (a,p) (1:ℝ)) = Pi.single (a,b) (1:ℝ) := by
  funext ⟨i,j⟩
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [tile,hi,hj]

theorem east_of_tile (s : S) (p : E)
    (h : ∀ v w, P *ᵥ tile s p v w = tile s p (P *ᵥ v) w) :
    ∃ B, P = east S E B := by
  refine ⟨Matrix.of fun i j => P (s,i) (s,j),?_⟩
  ext ⟨i,j⟩ ⟨a,b⟩
  have ht := h (Pi.single (s,b) 1) (Pi.single (a,p) 1)
  rw [tile_single,mulVec_single_one,mulVec_single_one] at ht
  have hh := congrFun ht (i,j)
  change P (i,j) (a,b) = ((1 : Matrix S S ℝ) ⊗ₖ Matrix.of fun i j => P (s,i) (s,j)) (i,j) (a,b)
  simpa only [tile,Pi.single_apply,Prod.mk.injEq,and_true,kronecker_apply,Matrix.one_apply,
    Matrix.of_apply,Matrix.col_apply] using hh

theorem west_of_tile (s : S) (p : E)
    (h : ∀ v w, P *ᵥ tile s p v w = tile s p v (P *ᵥ w)) :
    ∃ B, P = west S E B := by
  refine ⟨Matrix.of fun i j => P (i,p) (j,p),?_⟩
  ext ⟨i,j⟩ ⟨a,b⟩
  have ht := h (Pi.single (s,b) 1) (Pi.single (a,p) 1)
  rw [tile_single,mulVec_single_one,mulVec_single_one] at ht
  have hh := congrFun ht (i,j)
  change P (i,j) (a,b) = ((Matrix.of fun i j => P (i,p) (j,p)) ⊗ₖ (1 : Matrix E E ℝ)) (i,j) (a,b)
  simpa only [tile,Pi.single_apply,Prod.mk.injEq,true_and,kronecker_apply,Matrix.one_apply,
    Matrix.of_apply,Matrix.col_apply] using hh

end Sectors

end Kondo
