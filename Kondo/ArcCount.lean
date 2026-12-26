module

public import Kondo.FreqCode

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

def tri (i j : ℕ) : ℝ := if j ≤ i then 1/((i:ℝ)+1) else 0

theorem tri_nonneg (i j : ℕ) : 0 ≤ tri i j := by
  unfold tri
  split <;> positivity

theorem tri_row (N i : ℕ) : ∑ j ∈ range N, tri i j ≤ 1 := by
  unfold tri
  rw [← sum_filter]
  have hf : (range N).filter (fun j => j ≤ i) ⊆ range (i+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  apply (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_div_assoc,
    mul_one,div_self (by positivity)]

theorem arc_tri {c : ℕ} (hc : 0 < c) :
    (∑ i : ZMod N, ∑ j : ZMod N, tri (arc ((c:ZMod N)*i)) (arc ((c:ZMod N)*j))) ≤
      N*(2*(c:ℝ))^2 := by
  apply (arcs_sum hc (fun x => ∑ j : ZMod N, tri x (arc ((c:ZMod N)*j)))
    (fun x => sum_nonneg fun _ _ => tri_nonneg _ _)).trans
  have h (i : ℕ) : (∑ j : ZMod N, tri i (arc ((c:ZMod N)*j))) ≤ 2*c := by
    apply (arcs_sum hc (tri i) (tri_nonneg i)).trans
    exact mul_le_of_le_one_left (by positivity) (tri_row _ _)
  have hs := sum_le_sum (s := range N) fun i _ => h i
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*(c:ℝ))).trans_eq ?_
  ring

omit [NeZero N] in
theorem weak_tri {C : ℝ} (hg : 0 < g) (hs : 1 ≤ N * g)
    (i j : ℕ) (hi : (i:ℝ) ≤ C * N * r) (hj : (j:ℝ) ≤ C * N * r)
    (hc : 0 ≤ C) :
    weak g r ≤ ((1+C)*N) * (tri i j + tri j i) := by
  have he (v : ℕ) (hv : (v:ℝ) ≤ C*N*r) :
      weak g r ≤ (1+C)*N*(1/((v:ℝ)+1)) := by
    rw [weak,← mul_div_assoc,mul_one,div_le_div_iff₀ (hg.trans_le (le_max_left _ _))
      (by positivity)]
    have h1 := hs.trans (mul_le_mul_of_nonneg_left (le_max_left g r) (Nat.cast_nonneg N))
    have h2 := hv.trans (mul_le_mul_of_nonneg_left (le_max_right g r) (by positivity))
    linarith only [h1,h2]
  rcases le_total j i with h|h
  · refine (he _ hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_add_of_le_of_nonneg (by simp [tri,h]) (tri_nonneg _ _)
  refine (he _ hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact le_add_of_nonneg_of_le (tri_nonneg _ _) (by simp [tri,h])

end DOS

end Kondo
