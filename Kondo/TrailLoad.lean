module

public import Kondo.TrailTerm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

/-- Slightly overcount the on-site vertex by charging both ends. -/
theorem load_at (J : V → V → ℝ) (hj : ∀ i j, J i j = J j i)
    (hz : ∀ i, ∑ j, |J i j| ≤ 3) (i : V) :
    (∑ x, if i ∈ ends x then load J x else 0) ≤ 8 := by
  have hl (i : V) : ∑ j, load J (i,j) ≤ 4 := by
    simp [load,sum_add_distrib]
    linarith [hz i]
  have hr (i : V) : ∑ j, load J (j,i) ≤ 4 := by
    have h (j : V) : load J (j,i) = load J (i,j) := by
      simp only [load,hj j i,eq_comm (a := j) (b := i)]
    simp_rw [h]
    exact hl _
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j, ∑ k, ((if i = j then load J (j,k) else 0) +
        if i = k then load J (j,k) else 0) := by
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have hn := load_nn J (j,k)
      by_cases h : i = j <;> by_cases he : i = k <;> simp [ends,h,he] at * <;> grind
    _ = (∑ j, load J (i,j)) + ∑ j, load J (j,i) := by
      simp [sum_add_distrib]
    _ ≤ 8 := by linarith [hl i,hr i]

theorem load_step (J : V → V → ℝ) (hj : ∀ i j, J i j = J j i)
    (hz : ∀ i, ∑ j, |J i j| ≤ 3) (S : Finset V) :
    (∑ x, if Disjoint S (ends x) then 0 else load J x) ≤ 8 * S.card := by
  calc
    _ ≤ ∑ x, ∑ j ∈ S, if j ∈ ends x then load J x else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hn (i : V) (_ : i ∈ S) : 0 ≤ if i ∈ ends x then load J x else 0 := by
        split <;> first | exact load_nn _ _ | exact le_rfl
      split
      · exact sum_nonneg hn
      · rename_i he
        obtain ⟨i,hi,hx⟩ := not_disjoint_iff.mp he
        simpa [hx] using single_le_sum hn hi
    _ ≤ _ := by
      rw [sum_comm]
      have h := sum_le_sum (s := S) (fun j _ => load_at J hj hz j)
      rwa [sum_const,nsmul_eq_mul,mul_comm] at h

end Growth

end Kondo
