module

public import Kondo.Levels

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Levels

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

variable (L : Levels A) (w : Weights I)

/-- The transition-space inner product uses pᵢ+pⱼ even at zero temperature.
Zero-weight entries go to zero without a choice of a basis in a quotient. -/
def amp (X : Matrix I I ℝ) (t : I × I) : ℝ :=
  Real.sqrt (w.p t.1 + w.p t.2) * L.rep X t.1 t.2

def freq (t : I × I) := L.e t.2 - L.e t.1

def gen : Matrix (I × I) (I × I) ℂ := diagonal fun t => (L.freq t : ℂ)

def cols {V : Type} (X : V → Matrix I I ℝ) : Matrix (I × I) V ℂ :=
  Matrix.of fun t i => (L.amp w (X i) t : ℂ)

theorem amp_mul (X Y : Matrix I I ℝ) (i j : I) :
    L.amp w X (i,j) * L.amp w Y (i,j) =
      (w.p i + w.p j) * L.rep X i j * L.rep Y i j := by
  have ht := Real.sq_sqrt (add_nonneg (w.pos i) (w.pos j))
  simp only [amp]
  linear_combination L.rep X i j * L.rep Y i j * ht

theorem amp_anti (X Y : Matrix I I ℝ) :
    ∑ t, L.amp w X t * L.amp w Y t = L.avg w (anti Xᵀ Y) := by
  have hh : L.avg w (Y * Xᵀ) = ∑ i, ∑ j, w.p i * L.rep X i j * L.rep Y i j := by
    rw [avg_eq,rep_mul,rep_trans]
    simp only [Matrix.mul_apply,transpose_apply,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [Fintype.sum_prod_type,amp_mul,add_mul,sum_add_distrib,anti,map_add,hh,avg_pair]
  rw [add_comm]

theorem cols_apply {V : Type} (X : V → Matrix I I ℝ) (t : I × I) (i : V) :
    L.cols w X t i = (L.amp w (X i) t : ℂ) := rfl

theorem gram {V D : Type} (X : V → Matrix I I ℝ) (Y : D → Matrix I I ℝ)
    (x : V) (y : D) : ((L.cols w X)ᴴ * L.cols w Y) x y =
      (L.avg w (anti (X x)ᵀ (Y y)) : ℂ) := by
  rw [← L.amp_anti,Complex.ofReal_sum,Matrix.mul_apply]
  simp only [conjTranspose_apply,cols_apply,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul]

theorem amp_comm (X : Matrix I I ℝ) (t : I × I) :
    L.amp w (comm X A) t = L.freq t * L.amp w X t := by
  rw [amp,gap_rep,amp,freq]
  ring

theorem cols_comm {V : Type} (X : V → Matrix I I ℝ) :
    L.cols w (fun x => comm (X x) A) = L.gen * L.cols w X := by
  ext t x
  rw [cols_apply,amp_comm,gen,diagonal_mul,cols_apply,Complex.ofReal_mul]

theorem gen_adj : L.genᴴ = L.gen := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gen]
  simp [gen,hij,Ne.symm hij]

theorem cols_add {V : Type} (X Y : V → Matrix I I ℝ) :
    L.cols w (fun i => X i + Y i) = L.cols w X + L.cols w Y := by
  ext t i
  simp [cols_apply,amp,mul_add]

theorem cols_free {V : Type} [Fintype V] {J : V → V → ℝ} (hs : ∀ i j, J i j = J j i)
    (X : V → Matrix I I ℝ) :
    L.cols w (fun i => -∑ k, J i k • X k) = -(L.cols w X * hopping J) := by
  ext t i
  simp only [cols_apply,amp,map_neg,map_sum,map_smul,Matrix.neg_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_neg,Finset.mul_sum,
    Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul,Matrix.mul_apply,
    hopping,Matrix.of_apply]
  congr 1
  exact sum_congr rfl fun k _ => by rw [hs k i]; ring

end Levels

end Kondo
