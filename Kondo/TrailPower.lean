module

public import Kondo.TrailPeak
public import Kondo.GroundEntries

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

open Polymer

variable {A C D : Op V}

theorem top_bounds (L : Levels A) (i : Config V) :
    minEnergy A ≤ L.e i ∧ L.e i ≤ peak A := by
  have h := column_state L i
  have he : column L i A = L.e i := by
    change L.rep A i i = _
    rw [L.rep_self,diagonal_apply_eq]
  rw [← he]
  exact ⟨minEnergy_le _ h,le_peak h _⟩

theorem trace_ceiling (hA : Aᵀ = A) (ha : 0 < minEnergy A) (n : ℕ) :
    0 ≤ trace (A^n) ∧
    trace (A^n) ≤ Fintype.card (Config V) * peak A ^ n := by
  obtain ⟨L⟩ := Levels.exists_of_symm hA
  rw [← L.trace_rep,rep_power,L.rep_self,Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp only [Pi.pow_apply]
  constructor
  · exact sum_nonneg fun i _ => pow_nonneg (ha.le.trans (top_bounds L i).1) _
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
      (fun i _ => pow_le_pow_left₀ (ha.le.trans (top_bounds L i).1) (top_bounds L i).2 n)

theorem trace_floor (hA : Aᵀ = A) (n : ℕ) :
    (peak A ^ 2)^n ≤ trace (A^(2*n)) := by
  have h := root_le (X := -A) (by simp [hA]) n
  rw [pow_mul (-A),neg_sq,← pow_mul A] at h
  rwa [peak,neg_sq]

end Growth

end Kondo
