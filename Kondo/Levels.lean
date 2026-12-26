module

public import Kondo.LegMixed
public import Kondo.FreeBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

/-- A complete spectral resolution, including repeated eigenvalues. -/
structure Levels (A : Matrix I I ℝ) where
  U : Matrix I I ℝ
  e : I → ℝ
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  eigen : A * U = U * diagonal e

structure Weights (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

namespace Levels

theorem exists_of_symm (ha : Aᵀ = A) : Nonempty (Levels A) := by
  obtain ⟨e,v,he,hv,ho⟩ := real_spectrum A ha
  let U := Matrix.of fun i j => v j i
  refine ⟨⟨U,e,?_,?_,?_⟩⟩
  · ext i j
    rw [Matrix.one_apply]
    exact hv i j
  · ext i j
    have hh := congrArg (fun M : Matrix I I ℝ => M i j) ho
    rw [Matrix.sum_apply] at hh
    exact hh
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrFun (he j) i

variable (L : Levels A) (w : Weights I)

def rep : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun X := L.Uᵀ * X * L.U
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' t X := by simp

theorem rep_eq (X : Matrix I I ℝ) : L.rep X = L.Uᵀ * X * L.U := rfl

theorem rep_one : L.rep 1 = 1 := by rw [rep_eq,mul_one,L.left]

theorem rep_mul (X Y : Matrix I I ℝ) : L.rep (X*Y) = L.rep X * L.rep Y := by
  simp only [rep_eq,mul_assoc]
  rw [← mul_assoc L.U L.Uᵀ,L.right,one_mul]

theorem rep_trans (X : Matrix I I ℝ) : L.rep Xᵀ = (L.rep X)ᵀ := by
  simp only [rep_eq,transpose_mul,transpose_transpose,mul_assoc]

theorem rep_self : L.rep A = diagonal L.e := by
  rw [rep_eq,mul_assoc,L.eigen,← mul_assoc,L.left,one_mul]

def avg : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun X := ∑ i, w.p i * L.rep X i i
  map_add' X Y := by simp only [map_add,Matrix.add_apply,mul_add,sum_add_distrib]
  map_smul' t X := by
    simp only [RingHom.id_apply,map_smul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem avg_eq (X : Matrix I I ℝ) : L.avg w X = ∑ i, w.p i * L.rep X i i := rfl

theorem avg_one : L.avg w 1 = 1 := by simp [avg_eq,rep_one,w.mass]

theorem avg_trans (X : Matrix I I ℝ) : L.avg w Xᵀ = L.avg w X := by
  simp only [avg_eq,rep_trans,transpose_apply]

theorem avg_pair (X Y : Matrix I I ℝ) :
    L.avg w (Xᵀ * Y) = ∑ i, ∑ j, w.p j * L.rep X i j * L.rep Y i j := by
  rw [avg_eq,rep_mul,rep_trans]
  simp only [Matrix.mul_apply,Finset.mul_sum,transpose_apply,mul_assoc]
  exact sum_comm

theorem avg_pos (X : Matrix I I ℝ) : 0 ≤ L.avg w (Xᵀ * X) := by
  rw [L.avg_pair]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  rw [mul_assoc,← sq]
  exact mul_nonneg (w.pos j) (sq_nonneg _)

theorem gap_rep (X : Matrix I I ℝ) (i j : I) :
    L.rep (comm X A) i j = (L.e j - L.e i) * L.rep X i j := by
  rw [comm,map_sub,rep_mul,rep_mul,rep_self,Matrix.sub_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

end Levels

end Kondo
