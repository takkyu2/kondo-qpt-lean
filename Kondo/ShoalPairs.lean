module

public import Kondo.ShoalTriangle

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

variable {s : V → Bool}

theorem pair_sum (s : V → Bool) (B : Matrix V V ℝ) (i : V) :
    (∑ j, ∑ k, distinctPair B s i j k) =
      (∑ j, unlike B s i j)^2 - ∑ j, unlike B s i j^2 := by
  have he (j k : V) : distinctPair B s i j k =
      unlike B s i j * unlike B s i k - if j=k then unlike B s i j^2 else 0 := by
    by_cases hh : j=k <;> simp [distinctPair,hh,sq]
  simp only [he,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,sum_ite_eq,
    mem_univ,↓reduceIte,sq]

theorem sum_one (ht : ∀ i, ∑ j, B i j = 1) (s : V → Bool) (i : V) :
    (∑ j, unlike B s i j) = 1 - ∑ j, like B s i j := by
  rw [eq_sub_iff_add_eq,← sum_add_distrib,← ht i]
  exact sum_congr rfl fun j _ => by unfold unlike like; split <;> simp

theorem pair_bound (ht : ∀ i, ∑ j, B i j = 1) (hn : ∀ i j, 0 ≤ B i j)
    (hu : ∀ i, 0.1002 ≤ ∑ j, like B s i j)
    (hl : ∀ i, 0.071 ≤ ∑ j, unlike B s i j^2) (i : V) :
    0.01343*((∑ j, ∑ k, like B s i j*like B s i k) +
      3*∑ j, ∑ k, distinctPair B s i j k) ≤ 0.03 := by
  have hx : 0 ≤ ∑ j, unlike B s i j := sum_nonneg fun j _ => by
    unfold unlike; split; exact le_rfl; exact hn i j
  rw [sum_one ht s] at hx
  rw [pair_sum,sum_one ht s]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  linarith only [hl i,hu i,mul_nonneg (sub_nonneg.mpr (hu i)) hx]

end Shoal

end Kondo
