module

public import Kondo.TileBundle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

def inject (e : D × V ≃ W) (d : D) (A : Op V) :=
  bundle e (fun i => if i=d then A else 1)

omit [Fintype W] in
theorem inject_entry (e : D × V ≃ W) (d : D) (A : Op V) (x y : Config W) :
    inject e d A x y = A (divide e x d) (divide e y d) *
      ∏ i ∈ univ.erase d, (1:Op V) (divide e x i) (divide e y i) := by
  rw [inject,entry,← mul_prod_erase univ _ (mem_univ d),ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1])

def lift (e : D × V ≃ W) (d : D) : Op V →ₐ[ℝ] Op W where
  toFun := inject e d
  map_one' := by simp [inject,bundle_one]
  map_mul' A B := by
    rw [inject,inject,inject,bundle_mul]
    congr 1
    funext i
    by_cases h : i=d <;> simp [h]
  map_zero' := by ext; simp [inject_entry]
  map_add' A B := by ext; simp [inject_entry,add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    have h1 : inject e d 1 = 1 := by simp [inject,bundle_one]
    rw [← h1]
    ext
    simp [inject_entry,mul_assoc]

theorem lift_apply (e : D × V ≃ W) (d : D) (A : Op V) :
    lift e d A = bundle e (fun i => if i=d then A else 1) := rfl

theorem lift_trans (e : D × V ≃ W) (d : D) (A : Op V) :
    lift e d Aᵀ = (lift e d A)ᵀ := by
  rw [lift_apply,lift_apply,bundle_trans]
  congr 1
  funext i
  by_cases hh : i=d <;> simp [hh]

theorem lift_exp (e : D × V ≃ W) (d : D) (A : Op V) :
    lift e d (exp A) = exp (lift e d A) :=
  NormedSpace.map_exp (lift e d) (lift e d).toLinearMap.continuous_of_finiteDimensional A

end Tiling

end Kondo
