module

public import Kondo.WaveBasis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

def columnC (U : Matrix V V ℝ) (k : V) := fun i => (U i k:ℂ)

theorem columnC_eigen (h : FreeModes J U e) (k : V) :
    hopping J *ᵥ columnC U k = (-(e k:ℂ)) • columnC U k := by
  ext i : 1
  have hh := congrArg (fun A : Matrix V V ℝ => A i k) h.2.2
  change (oneBody J * U) i k = (U * diagonal e) i k at hh
  rw [Matrix.mul_diagonal] at hh
  simp only [Matrix.mul_apply,oneBody,of_apply,neg_mul,sum_neg_distrib] at hh
  simp only [mulVec,dotProduct,hopping,of_apply,columnC,Pi.smul_apply,smul_eq_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [neg_eq_iff_eq_neg.mp hh]
  push_cast
  ring

theorem columnC_sq (h : FreeModes J U e) (k : V) :
    hopping J *ᵥ (hopping J *ᵥ columnC U k) = ((e k:ℂ)^2) • columnC U k := by
  rw [columnC_eigen h,Matrix.mulVec_smul,columnC_eigen h,smul_smul,neg_mul_neg,sq]

theorem columnC_unit (h : FreeModes J U e) (x y : V) :
    ∑ k, columnC U k y * columnC U k x = if y = x then 1 else 0 := by
  have hh := congrArg (fun A : Matrix V V ℝ => A y x) h.2.1
  change (U * Uᵀ) y x = (1 : Matrix V V ℝ) y x at hh
  rw [Matrix.one_apply,Matrix.mul_apply] at hh
  simp only [transpose_apply] at hh
  simp only [columnC,← Complex.ofReal_mul,← Complex.ofReal_sum,hh]
  split <;> simp

def qRow (s : ℝ) (e y : V → ℝ) := ∑ k, (s^2+e k^2)⁻¹ * y k^2

theorem qRow_eq (h : FreeModes J U e) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (x : V) :
    qRow s e (U x) = qSq J x s := by
  let B := (freeR J s)ᴴ * freeR J s
  have h1 : (∑ k, (B *ᵥ columnC U k) x * columnC U k x) =
      (↑(qRow s e (U x)):ℂ) := by
    rw [qRow,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k _
    unfold B
    rw [inv_mode hj hs (columnC_sq h k),Pi.smul_apply,smul_eq_mul,mul_assoc]
    simp only [columnC,Complex.ofReal_mul,Complex.ofReal_pow,sq (U x k : ℂ)]
  have h2 : (∑ k, (B *ᵥ columnC U k) x * columnC U k x) = B x x := by
    simp only [mulVec,dotProduct,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,columnC_unit h]
    simp [mul_ite]
  apply Complex.ofReal_injective
  rw [← h1,h2]
  exact gram_entry (freeR J s) x

end DOS

end Kondo
