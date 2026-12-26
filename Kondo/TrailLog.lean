module

public import Kondo.TrailPower
public import Kondo.EdgeGeom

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

variable {A B C : Op V} {p : ℝ}

theorem peak_compare (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C)
    (hb : 0 < minEnergy B) (hc : 0 < minEnergy C)
    (ht : ∀ n : ℕ, n ≠ 0 → trace (A ^ n)^2 ≤
      Real.exp (n*p) * (trace (B^n) * trace (C^n))) :
    peak A ^ 2 ≤ Real.exp p * (peak B * peak C) := by
  rw [← abs_of_nonneg (sq_nonneg (peak A))]
  apply geo_comp (sq_nonneg (Fintype.card (Config V) : ℝ))
    (Real.exp_pos _) (mul_pos (peak_pos hb) (peak_pos hc))
  intro n hn
  have hl := trace_floor hA n
  obtain ⟨hp,hq⟩ := trace_ceiling hB hb (2*n)
  obtain ⟨hr,hs⟩ := trace_ceiling hC hc (2*n)
  have hx := (pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) n) hl 2).trans
    (ht (2*n) (by omega))
  rw [← pow_mul,mul_comm n 2,pow_mul,Real.exp_nat_mul] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul hq hs hr (hp.trans hq)).trans_eq ?_
  rw [mul_pow]
  ring

theorem log_compare (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C)
    (ha : 0 < minEnergy A) (hb : 0 < minEnergy B) (hc : 0 < minEnergy C)
    (ht : ∀ n : ℕ, n ≠ 0 → trace (A ^ n)^2 ≤
      Real.exp (n*p) * (trace (B^n) * trace (C^n))) :
    2 * Real.log (peak A) ≤ p + (Real.log (peak B) + Real.log (peak C)) := by
  have h := Real.log_le_log (pow_pos (peak_pos ha) 2) (peak_compare hA hB hC hb hc ht)
  rwa [Real.log_pow,Nat.cast_ofNat,Real.log_mul (Real.exp_pos _).ne'
    (mul_pos (peak_pos hb) (peak_pos hc)).ne',Real.log_exp,
    Real.log_mul (peak_pos hb).ne' (peak_pos hc).ne'] at h

end Growth

end Kondo
