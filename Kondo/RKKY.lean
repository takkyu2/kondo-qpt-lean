module

public import Kondo.SpinAxis

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def pairWeight (K : V → V → ℝ) (η : V → ℝ) (i j : V) :=
  -(η i * η j * K j i) / ((2:ℕ):ℝ)

def rkky (K : V → V → ℝ) (η : V → ℝ) : Op V :=
  ∑ i, ∑ j, pairWeight K η i j • spinPair i j

def incidence (K : V → V → ℝ) (η : V → ℝ) (j : V) :=
  (∑ i, |pairWeight K η i j|) + ∑ i, |pairWeight K η j i|

theorem rkky_trans (K : V → V → ℝ) (η : V → ℝ) :
    (rkky K η)ᵀ = rkky K η := by
  simp only [rkky,transpose_sum,transpose_smul,spinPair_trans]

theorem rkky_comm (K : V → V → ℝ) (η : V → ℝ)
    (h : ∀ i j, comm A (spinPair i j) = 0) : comm A (rkky K η) = 0 := by
  simp only [rkky,comm_sumR,comm_smulR,h,smul_zero,sum_const_zero]

theorem cap_rkky (K : V → V → ℝ) (η : V → ℝ) :
    Cap (rkky K η) (∑ i, ∑ j, |pairWeight K η i j| * (5/4)) :=
  Cap.sum _ fun i _ => Cap.sum _ fun j _ => (cap_pair i j).scale _

theorem cap_at (K : V → V → ℝ) (η : V → ℝ) (k : V) :
    Cap (comm (atSite k locZ) (rkky K η)) ((5/4) * incidence K η k) := by
  let f (i j : V) := if i = k then |pairWeight K η k j| else (0:ℝ)
  let g (i j : V) := if j = k then |pairWeight K η i k| else (0:ℝ)
  have hs : (5/4) * incidence K η k =
      ∑ i, ∑ j, (5/4) * (f i j + g i j) := by
    simp only [← Finset.mul_sum,sum_add_distrib]
    congr 1
    rw [incidence,add_comm]
    congr 1
    · rw [sum_comm]
      simp [f]
    simp [g]
  rw [hs]
  simp only [rkky,comm_sumR,comm_smulR]
  apply Cap.sum
  intro i _
  apply Cap.sum
  intro j _
  have hh := ((cap_z k).commutator (cap_pair i j)).scale (pairWeight K η i j)
  by_cases hi : i = k
  · subst i
    apply hh.mono
    simp only [f,g,↓reduceIte]
    split <;> linarith [abs_nonneg (pairWeight K η k j),abs_nonneg (pairWeight K η k k)]
  by_cases hj : j = k
  · subst j
    apply hh.mono
    simp only [f,g,hi,↓reduceIte]
    linarith
  rw [pair_out k i j (Ne.symm hi) (Ne.symm hj),smul_zero]
  simpa [f,g,hi,hj] using (Cap.zero (I := Config V))

end Kondo
