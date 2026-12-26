module

public import Kondo.RevWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

def conv (b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), b i * b (n-i)

def sector (m r : ℕ) := ((range r) ×ˢ (range r)).filter fun p => p.1+p.2 < m

theorem triangle (m r : ℕ) (h : m ≤ r) (f : ℕ × ℕ → ℝ) :
    (∑ p ∈ sector m r, f p) =
      ∑ n ∈ range m, ∑ i ∈ range (n+1), f (i,n-i) := by
  have hh : ∀ p ∈ sector m r, p.1+p.2 ∈ range m :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to (g := fun p => p.1+p.2) hh]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  apply sum_nbij' (fun p => p.1) (fun i => (i,n-i))
  · simp only [sector,mem_filter,mem_product,mem_range]
    intros
    omega
  · simp only [sector,mem_filter,mem_product,mem_range]
    intros
    omega
  · rintro ⟨i,j⟩ hij
    simp only [mem_filter] at hij
    simp only [Prod.mk.injEq,true_and]
    omega
  · intros; rfl
  rintro ⟨i,j⟩ hij
  have hn' : i+j=n := (mem_filter.mp hij).2
  simp [← hn']

theorem bounds (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (m : ℕ) :
    (∑ k ∈ range m, conv b k) ≤ (∑ i ∈ range m, b i)^2 ∧
    (∑ i ∈ range m, b i)^2 ≤ ∑ k ∈ range (2*m), conv b k := by
  let f := fun p : ℕ × ℕ => b p.1*b p.2
  have hf (p : ℕ × ℕ) : 0 ≤ f p := mul_nonneg (hb _) (hb _)
  have ht : (∑ i ∈ range m, b i)^2 = ∑ p ∈ (range m) ×ˢ (range m), f p := by
    simp only [sq,sum_product,f,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  rw [ht]
  unfold conv
  constructor
  · rw [← triangle m m le_rfl f]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hf p
  rw [← triangle (2*m) (2*m) le_rfl f]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hf p
  simp only [subset_iff,sector,mem_product,mem_range,mem_filter]
  intros
  omega

end Reverse

end Kondo
