module

public import Kondo.GasCompare
public import Kondo.EdgePower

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
variable {A B : Op V} {c : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

def peak (A : Op V) := -minEnergy (-A)

theorem le_peak (h : State ω) (A : Op V) : ω A ≤ peak A := by
  simpa [peak,le_neg] using minEnergy_le (-A) h

theorem peak_eq (A : Op V) : ∃ ω, State ω ∧ peak A = ω A := by
  obtain ⟨ω,hw,h⟩ := minEnergy_exists (-A)
  exact ⟨ω,hw,by simp [peak,h]⟩

theorem peak_pos (ha : 0 < minEnergy A) : 0 < peak A :=
  (ha.trans_le (minEnergy_le _ (vac_half V).1)).trans_le (le_peak (vac_half V).1 _)

theorem peak_le (hA : Aᵀ = A) (h : Below A (c • 1)) : peak A ≤ c := by
  obtain ⟨ω,hw,he⟩ := peak_eq A
  rw [he]
  simpa [hw.1] using h.states hA (by simp) hw

theorem below_peak (A : Op V) : Below A (peak A • 1) := by
  apply below_of_states
  intro ω h
  simpa [h.1] using le_peak h A

theorem order_trans (A : Op V) (ha : 0 < minEnergy A) :
    Below A (Real.exp (Real.log (peak A)) • 1) := by
  rw [Real.exp_log (peak_pos ha)]
  exact below_peak _

theorem cap_sandwich (A D : Op V) {d : ℝ} (hd : Cap D d) (h : Below A (Real.exp c • 1)) :
    Below (Dᵀ * A * D) ((Real.exp c * d^2) • 1) := by
  refine (h.congr D).trans ?_
  intro v
  rw [mul_smul_comm,smul_mul_assoc,mul_one,smul_mulVec,smul_mulVec,one_mulVec,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← Cap.gram,dot_sq,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg _) (hd.2 _) _) (Real.exp_pos _).le

end Growth

end Kondo
