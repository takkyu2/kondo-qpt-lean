module

public import Kondo.Lattice

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

def tensorOp (A : V → Atom) : Op V :=
  .of fun x y => ∏ i, A i (x i) (y i)

theorem tensorOp_apply (A : V → Atom) (x y : Config V) :
    tensorOp A x y = ∏ i, A i (x i) (y i) := rfl

@[simp] theorem tensorOp_one : tensorOp (fun _ : V => 1) = 1 := by
  ext x y
  simp [tensorOp_apply, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]

theorem tensorOp_mul (A B : V → Atom) :
    tensorOp A * tensorOp B = tensorOp (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorOp_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => Orb)
    (fun i b => A i (x i) b * B i b (y i))).symm

@[simp] theorem tensorOp_trans (A : V → Atom) :
    (tensorOp A)ᵀ = tensorOp (fun i => (A i)ᵀ) := by rfl

theorem tensorOp_zero {A : V → Atom} {i : V} (h : A i = 0) : tensorOp A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (mem_univ i) (by simp [h])

theorem tensorOp_local (i : V) (A : Atom) :
    tensorOp (fun j => if j = i then A else 1) = atSite i A := by
  ext x y
  rw [tensorOp_apply, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [↓reduceIte]
  have hp : (∏ j ∈ univ.erase i, (if j = i then A else 1) (x j) (y j)) =
      if Function.update x i (y i) = y then (1 : ℝ) else 0 := by
    have he : Function.update x i (y i) = y ↔ ∀ j ∈ univ.erase i, x j = y j := by
      constructor
      · intro h j hj
        simpa [Function.update_of_ne (mem_erase.mp hj).1] using congrFun h j
      · intro h
        funext j
        by_cases hj : j = i
        · simp [hj]
        · rw [Function.update_of_ne hj]
          exact h j (mem_erase.mpr ⟨hj, mem_univ _⟩)
    simp only [he]
    calc
      _ = ∏ j ∈ univ.erase i, if x j = y j then (1 : ℝ) else 0 := by
        apply prod_congr rfl
        intro j hj
        simp only [(mem_erase.mp hj).1, ↓reduceIte, Matrix.one_apply]
      _ = _ := by simp [Finset.prod_ite_zero]
  rw [hp]
  simp [atSite]

theorem local_tensor (A : V → Atom) (i : V) (B : Atom) :
    atSite i B * tensorOp A = tensorOp (Function.update A i (B * A i)) := by
  rw [← tensorOp_local, tensorOp_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem tensor_local (A : V → Atom) (i : V) (B : Atom) :
    tensorOp A * atSite i B = tensorOp (Function.update A i (A i * B)) := by
  rw [← tensorOp_local, tensorOp_mul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem tensor_scale {A : V → Atom} {i : V} (a : ℝ) :
    tensorOp (Function.update A i (a • A i)) = a • tensorOp A := by
  ext x y
  simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => A j (x j) (y j)) (mem_univ i),
    Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem tensor_eigen {A : V → Atom} {B : Atom} {i : V} {a : ℝ}
    (h : B * A i = a • A i) : atSite i B * tensorOp A = a • tensorOp A := by
  rw [local_tensor, h, tensor_scale]

theorem tensor_comm (A : V → Atom) {B : Atom} {i : V}
    (h : B * A i = A i * B) : atSite i B * tensorOp A = tensorOp A * atSite i B := by
  rw [local_tensor, tensor_local, h]

theorem tensor_resolution {D : Type} [Fintype D] (a : D → Atom) (h : ∑ t, a t = 1) :
    (∑ I : V → D, tensorOp (fun i => a (I i))) = 1 := by
  rw [← tensorOp_one]
  ext x y
  simp only [Matrix.sum_apply, tensorOp_apply]
  rw [← Fintype.prod_sum (κ := fun _ => D) (fun i t => a t (x i) (y i))]
  simp_rw [← Matrix.sum_apply, h]

end Kondo
