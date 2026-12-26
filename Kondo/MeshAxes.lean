module

public import Kondo.MeshNorm
public import Kondo.MeshShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A B : Matrix I I ℝ} {H K : Matrix V V ℝ}

def along (V : Type) [DecidableEq V] (A : Matrix I I ℝ) := A ⊗ₖ (1 : Matrix V V ℝ)
def across (I : Type) [DecidableEq I] (H : Matrix V V ℝ) := (1 : Matrix I I ℝ) ⊗ₖ H

omit [DecidableEq I] in
theorem along_vec (A : Matrix I I ℝ) (u : I × V → ℝ) (i : I) (x : V) :
    (along V A *ᵥ u) (i,x) = (A *ᵥ (fun j => u (j,x))) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,along,Matrix.one_apply]

omit [DecidableEq V] in
theorem across_vec (H : Matrix V V ℝ) (u : I × V → ℝ) (i : I) (x : V) :
    (across I H *ᵥ u) (i,x) = (H *ᵥ (fun y => u (i,y))) x := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,across,Matrix.one_apply,ite_mul]

omit [DecidableEq I] in
theorem lift_peak (p : Peak A B) (V : Type) [Fintype V] [DecidableEq V] :
    Peak (along V A) (along V B) := by
  rintro u v ⟨i,x⟩ h
  rw [along_vec,along_vec,along_vec]
  exact p (fun j => u (j,x)) (fun j => v (j,x)) i (fun j => h (j,x))

omit [DecidableEq V] in
theorem space_peak (p : Peak H K) (I : Type) [Fintype I] [DecidableEq I] :
    Peak (across I H) (across I K) := by
  rintro u v ⟨i,x⟩ h
  rw [across_vec,across_vec,across_vec]
  exact p (fun y => u (i,y)) (fun y => v (i,y)) x (fun y => h (i,y))

omit [Fintype I] [DecidableEq I] in
theorem along_trans (A : Matrix I I ℝ) (V : Type) [DecidableEq V] :
    (along V A)ᵀ = along V Aᵀ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [along,Matrix.one_apply,eq_comm]

omit [Fintype V] [DecidableEq V] in
theorem across_trans (I : Type) [DecidableEq I] (H : Matrix V V ℝ) :
    (across I H)ᵀ = across I Hᵀ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [across,Matrix.one_apply,eq_comm]

theorem axes_comm (A : Matrix I I ℝ) (H : Matrix V V ℝ) :
    along V A * across I H = across I H * along V A := by
  simp only [along,across,← mul_kronecker_mul,one_mul,mul_one]

end Mesh

end Kondo
